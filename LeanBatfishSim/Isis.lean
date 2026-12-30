import LeanBatfishSim.Ospf

/-!
# IS-IS in the engine

IS-IS routes do not depend on BGP, so the engine computes them in its IGP phase, by
synchronous iteration of the declarative IS-IS exchange (`LeanBatfish.Isis`) to its fixed
point: first from the processes' interfaces, then again with the routes they redistribute
from their main RIBs as they stand after that.
-/

namespace LeanBatfishSim

open LeanBatfish

/-- An IS-IS process and its adjacencies. -/
structure IsisProc where
  host : String
  vrf : String
  config : Configuration
  process : IsisProcess
  exportPolicy : Option RoutingPolicy
  local1 : Array Route
  local2 : Array Route
  /-- The adjacencies on which it receives routes, with the index of the sending process. -/
  incoming : Array (Nat × Isis.Adjacency) := #[]
  deriving Inhabited

/-- The IS-IS processes of a network and their tables at each level. -/
structure IsisNet where
  procs : Array IsisProc
  l1 : Array (Array Route)
  l2 : Array (Array Route)
  /-- The routes each process redistributes. -/
  ext : Array (Array Route)
  deriving Inhabited

def IsisNet.build (configs : Array Configuration) (edges : Array Layer3Edge) :
    EvalM IsisNet := do
  let mut procs : Array IsisProc := #[]
  for c in configs do
    for (_, v) in c.vrfs.qsort (·.1 < ·.1) do
      let some p := v.isisProcess | continue
      procs := procs.push {
        host := c.hostname, vrf := v.name, config := c, process := p
        exportPolicy := p.exportPolicy.bind c.routingPolicies.find?
        local1 := (← Isis.localRoutes c v.name p .level1) ++ (← Isis.attachedDefault c p)
        local2 := ← Isis.localRoutes c v.name p .level2 }
  let iface? (ni : NodeInterface) : Option Interface :=
    (configs.find? (·.hostname == ni.host)).bind (·.interfaces.find? ni.iface)
  for e in edges do
    let (some ti, some hi) := (iface? e.tail, iface? e.head) | continue
    let (some t, some h) := (procs.findIdx? (fun p => p.host == e.tail.host && p.vrf == ti.vrf),
      procs.findIdx? (fun p => p.host == e.head.host && p.vrf == hi.vrf)) | continue
    for adj in Isis.adjacencies procs[t]!.process ti procs[h]!.process hi do
      procs := procs.modify h fun p => { p with incoming := p.incoming.push (t, adj) }
  let empty := Array.replicate procs.size #[]
  return { procs, l1 := empty, l2 := empty, ext := empty }

/-- Iterate the exchange synchronously to its fixed point. -/
def IsisNet.converge (net : IsisNet) : EvalM IsisNet := do
  let admins ← net.procs.mapM (Isis.admins ·.config)
  let mut net := net
  for _ in [0:maxRounds] do
    let mut l1 := #[]
    let mut l2 := #[]
    for i in [0:net.procs.size] do
      let p := net.procs[i]!
      let received (level : IsisLevel) : Array Route := Id.run do
        let mut out := #[]
        for (j, adj) in p.incoming do
          if adj.level != level then continue
          let q := net.procs[j]!
          out := out ++ (Isis.sent admins[j]! q.process level net.l1[j]! net.l2[j]!).map
            (Isis.receive admins[i]! adj)
        return out
      let ext := net.ext[i]!
      let t1 := Isis.best (p.local1 ++ (if p.process.level1 then ext else #[]) ++ received .level1)
      l1 := l1.push t1
      l2 := l2.push (Isis.level2Table admins[i]! p.process
        (p.local2 ++ (if p.process.level1 then #[] else ext)) (received .level2) t1)
    if l1 == net.l1 && l2 == net.l2 then return net
    net := { net with l1, l2 }
  throw "IS-IS routes did not converge"

/-- Redistribute each process's main-RIB routes, given by VRF. -/
def IsisNet.redistribute (net : IsisNet) (main : String → String → Array Route) :
    EvalM IsisNet := do
  let ext ← net.procs.mapM fun p => do
    let some pol := p.exportPolicy | return #[]
    (main p.host p.vrf).filterMapM (Isis.redistribute p.config p.process pol)
  return { net with ext }

/-- The routes the IS-IS process of a VRF offers its main RIB. -/
def IsisNet.mainRibRoutes (net : IsisNet) (host vrf : String) : Array Route :=
  match net.procs.findIdx? fun p => p.host == host && p.vrf == vrf with
  | some i => Isis.mainRibRoutes net.procs[i]!.process net.l1[i]! net.l2[i]!
  | none => #[]

/-- The IS-IS tables of a VRF. -/
def IsisNet.tables (net : IsisNet) (host vrf : String) : Array Route × Array Route :=
  match net.procs.findIdx? fun p => p.host == host && p.vrf == vrf with
  | some i => (net.l1[i]!, net.l2[i]!)
  | none => (#[], #[])

end LeanBatfishSim
