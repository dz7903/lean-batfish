import LeanBatfishSim.Answer
import LeanBatfishSim.Dynamics
import LeanBatfish.Decode.Snapshot

/-!
# `lean-batfish-sim`

Command-line entry point of the simulator.
-/

open Lean LeanBatfish

namespace LeanBatfishSim

def usage : String :=
  "usage: lean-batfish-sim <command> ...\n\n" ++
  "  answer [--dynamics] [--network <prefix>] <snapshot-dir> <question>...\n" ++
  "            simulate the network exported in <snapshot-dir> and print the answers to\n" ++
  "            the questions (routes, fibs, bgpRib) as one JSON object; with --dynamics,\n" ++
  "            run the declarative dynamics (LeanBatfish.Model) to a fixed point instead;\n" ++
  "            with --network, only the rows for <prefix>\n" ++
  "  check-stable <snapshot-dir>\n" ++
  "            check that the simulator's converged state is a stable state of the\n" ++
  "            declarative dynamics (LeanBatfish.Model); print the routers it is not stable at\n" ++
  "  exports <snapshot-dir> <prefix>\n" ++
  "            run the declarative dynamics to a fixed point and list, for each BGP peer\n" ++
  "            outside the network, the routes for networks overlapping <prefix> that\n" ++
  "            the network sends it\n" ++
  "  forward <snapshot-dir> <ip>\n" ++
  "            run the declarative dynamics to a fixed point and list what each router\n" ++
  "            does with a packet to <ip> (`LeanBatfish.Model.Network.forward`)\n" ++
  "  inspect <viModel.json>\n" ++
  "            list the nodes and VRFs of a Batfish viModel export\n" ++
  "  decode <viModel.json>...\n" ++
  "            decode each export strictly; print `ok` or the reason it is rejected"

open Decode (readJson)

def inspect (path : System.FilePath) : IO UInt32 := do
  match Decode.viModelNodes (← readJson path) with
  | .error e => IO.eprintln e; pure 1
  | .ok nodes =>
    for (host, config) in nodes do
      let format := (config.getObjValAs? String "configurationFormat").toOption.getD "?"
      let vrfs := match config.getObjVal? "vrfs" >>= Json.getObj? with
        | .ok m => m.foldl (fun (acc : Array String) k _ => acc.push k) #[]
        | .error _ => #[]
      IO.println s!"{host} [{format}] vrfs: {", ".intercalate vrfs.toList}"
    pure 0

/-- Decode each file; print one line per file. Exits with 1 if any file is rejected. -/
def decode (paths : List String) : IO UInt32 := do
  let mut failed := false
  for path in paths do
    match Decode.network (← readJson path) with
    | .ok configs => IO.println s!"{path}\tok\t{configs.size} nodes"
    | .error r =>
      failed := true
      IO.println s!"{path}\t{toString r}"
  pure (if failed then 1 else 0)

/-- The part of a data plane for prefix `p`. -/
def DataPlane.restrict (dp : DataPlane) (p : Prefix) : DataPlane :=
  { dp with
    vrfs := dp.vrfs.map fun v =>
      { v with rib := { offered := match v.rib.offered[p]? with
                          | some rs => ({} : Std.HashMap Prefix (Array Route)).insert p rs
                          | none => {} }
               fib := v.fib.filter (·.route.network == p) }
    bgp := dp.bgp.map fun (node, vrf, routes) => (node, vrf, routes.filter (·.network == p)) }

/-- Simulate the snapshot exported in `dir` and print the answers to `qs`, for prefix `only`
if given. Exits with 3 if the network is outside the modeled subset and 4 if the simulation
fails. -/
def answer (dir : System.FilePath) (qs : List String) (dynamics : Bool := false)
    (only : Option Prefix := none) : IO UInt32 := do
  for q in qs do
    unless questions.any (·.1 == q) do
      IO.eprintln s!"unknown question {q}; known: {", ".intercalate (questions.map (·.1))}"
      return 2
  match ← Decode.snapshot dir with
  | .error (.rejected r) => IO.println (Json.mkObj [("rejected", toString r)]).compress; pure 3
  | .error (.failed e) => throw <| .userError e
  | .ok s =>
    let dp : EvalM DataPlane := if dynamics then do
        let N ← Model.Network.build s
        let (X, _) ← runDynamics N
        dataPlaneOf N X
      else simulate s.configs s.topology s.announcements
    match dp with
    | .error e => IO.println (Json.mkObj [("failed", e)]).compress; pure 4
    | .ok dp =>
      let dp := match only with | some p => dp.restrict p | none => dp
      let answers := qs.filterMap fun q => (questions.find? (·.1 == q)).map fun (_, f) => (q, f dp)
      IO.println (Json.mkObj answers).compress
      pure 0

/-- Check that the converged state is a stable state of the dynamics. Exits with 1 if not,
3 if the network is outside the modeled subset and 4 if the simulation fails. -/
def checkStable (dir : System.FilePath) : IO UInt32 := do
  match ← Decode.snapshot dir with
  | .error (.rejected r) => IO.println (Json.mkObj [("rejected", toString r)]).compress; pure 3
  | .error (.failed e) => throw <| .userError e
  | .ok s =>
    let result : EvalM _ := do
      let N ← Model.Network.build s
      unstableRouters N (← simulate s.configs s.topology s.announcements)
    match result with
    | .error e => IO.println (Json.mkObj [("failed", e)]).compress; pure 4
    | .ok unstable =>
      let rows := unstable.map fun (h, v, ts) =>
        Json.mkObj [("node", h), ("vrf", v), ("tables", toJson ts)]
      IO.println (Json.mkObj [("stable", unstable.isEmpty), ("unstable", Json.arr rows)]).compress
      pure (if unstable.isEmpty then 0 else 1)

/-- What the network sends its peers outside the network for networks overlapping `p`, in the
fixed point of the declarative dynamics. -/
def exports (dir : System.FilePath) (p : Prefix) : IO UInt32 := do
  match ← Decode.snapshot dir with
  | .error (.rejected r) => IO.println (Json.mkObj [("rejected", toString r)]).compress; pure 3
  | .error (.failed e) => throw <| .userError e
  | .ok s =>
    let result : EvalM (Array Json) := do
      let N ← Model.Network.build s
      let (X, _) ← runDynamics N
      let mut rows := #[]
      for r in N.routers do
        for (ip, sess) in r.externalPeers do
          for x in ← r.exports (X.getD r.index {}) sess do
            if !(x.network.containsIp p.addr || p.containsIp x.network.addr) then continue
            rows := rows.push (Json.mkObj [("node", r.config.hostname), ("vrf", r.vrf.name),
              ("peer", toString ip), ("peerAs", sess.remoteAs), ("network", toString x.network),
              ("asPath", toString (repr x.asPath)),
              ("communities", toJson (x.communities.toArray.map (toString ·.toInt)))])
      return rows
    match result with
    | .error e => IO.println (Json.mkObj [("failed", e)]).compress; pure 4
    | .ok rows => IO.println (Json.arr rows).compress; pure 0

/-- What each router does with a packet to `dst`, in the fixed point of the dynamics. -/
def forward (dir : System.FilePath) (dst : Ip) : IO UInt32 := do
  match ← Decode.snapshot dir with
  | .error (.rejected r) => IO.println (Json.mkObj [("rejected", toString r)]).compress; pure 3
  | .error (.failed e) => throw <| .userError e
  | .ok s =>
    let result : EvalM (Array Json) := do
      let N ← Model.Network.build s
      let (X, _) ← runDynamics N
      let st := N.ofArray X
      return (List.finRange N.size).toArray.map fun i =>
        let r := N.routers[i]
        let hops := (N.forward i (st i) dst).map fun (h : Theory.Hop N.size) => match h with
          | .forward j => Json.mkObj [("forward", N.routers[j].config.hostname ++ ":" ++ N.routers[j].vrf.name)]
          | .accept => "accept"
          | .drop => "drop"
          | .exit => "exit"
        let exits := match Model.Network.fibActions r (st i).main dst with
          | .ok acts => acts.toList.filterMap fun (a : FibAction) => match a with
              | .forward iface arp => some s!"{iface} {(arp.getD dst)}"
              | _ => none
          | .error e => [e]
        Json.mkObj [("node", r.config.hostname), ("vrf", r.vrf.name), ("hops", toJson hops),
          ("actions", toJson exits)]
    match result with
    | .error e => IO.println (Json.mkObj [("failed", e)]).compress; pure 4
    | .ok rows => IO.println (Json.arr rows).compress; pure 0

end LeanBatfishSim

def main (args : List String) : IO UInt32 := do
  match args with
  | "answer" :: "--dynamics" :: "--network" :: p :: dir :: qs@(_ :: _) => match Prefix.parse? p with
    | some p => LeanBatfishSim.answer dir qs true (some p)
    | none => IO.eprintln s!"bad prefix {p}"; pure 2
  | "answer" :: "--dynamics" :: dir :: qs@(_ :: _) => LeanBatfishSim.answer dir qs true
  | "answer" :: "--network" :: p :: dir :: qs@(_ :: _) => match Prefix.parse? p with
    | some p => LeanBatfishSim.answer dir qs (only := some p)
    | none => IO.eprintln s!"bad prefix {p}"; pure 2
  | "answer" :: dir :: qs@(_ :: _) => LeanBatfishSim.answer dir qs
  | ["check-stable", dir] => LeanBatfishSim.checkStable dir
  | ["exports", dir, p] => match Prefix.parse? p with
    | some p => LeanBatfishSim.exports dir p
    | none => IO.eprintln s!"bad prefix {p}"; pure 2
  | ["forward", dir, ip] => match Ip.parse? ip with
    | some ip => LeanBatfishSim.forward dir ip
    | none => IO.eprintln s!"bad address {ip}"; pure 2
  | ["inspect", path] => LeanBatfishSim.inspect path
  | "decode" :: paths@(_ :: _) => LeanBatfishSim.decode paths
  | _ => IO.eprintln LeanBatfishSim.usage; pure 2
