import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Reject
import experiments.fattree.runs.trial.Lemmas

/-!
# Computed data for the proof

`theU`: for each router, the routes for the destination it may ever hold (a fixpoint of
exports, imports and redistribution from `edge0_0`'s routes). The checks that the proof
evaluates (`native_decide`) are stated here as boolean functions.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addU (u : Array Route) (o : EvalM (Option Route)) : Array Route :=
  match o with
  | .ok (some y) => if blk y.network && !u.contains y then u.push y else u
  | _ => u

/-- One round of the fixpoint. -/
def roundU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  (List.range N.size).toArray.map fun i =>
    let r := N.routers[i]!
    let u := U[i]!
    let u := r.base.foldl (fun u b => if blk b.network && !u.contains b then u.push b else u) u
    let u := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (fun u (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => U[i]!.foldl (fun u x =>
              if blk x.network then addU u (Bgp.redistribute r.config p pol mech x) else u) u
          | none => u) u
      | none => u
    r.bgpLinks.foldl (fun u l =>
      match N.routers[l.sender]? with
      | some k => U[l.sender]!.foldl (fun u x =>
          if !blk x.network then u else
          let u := match Bgp.exportRoute k.config l.session.reverse x with
            | .ok (some y) => addU u (Bgp.importRoute r.config l.session y)
            | _ => u
          if x.isBgpRoute then u else
          match Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => addU u (Bgp.importRoute r.config l.session y)
            | _ => u) u
      | none => u) u

def iterU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let U' := roundU N U; if U' == U then U else iterU N n U'

def theU : Array (Array Route) := iterU network 20 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := theU.getD i #[]

/-- `edge0_0`, the origin. -/
def root : Nat := 300

/-! ## Liveness -/

/-- The depth of a router in the spanning tree from `edge0_0`. -/
def depthOf (N : Network) (i : Nat) : Nat :=
  let h := (N.routers.getD i default).config.hostname
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- The route `z` has a next hop in a connected subnet of `r`. -/
def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c =>
      !c.nonRouting && !c.nonForwarding && c.network == Prefix.make nh c.network.len
  | _ => false

/-- Every best route for the destination router `l.sender` may hold reaches `r` over `l`. -/
def linkLive (N : Network) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    (U l.sender).all fun b => !blk b.network || (l.sender == root && !b.nonRouting) ||
      match Bgp.exportRoute k.config l.session.reverse b with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => nhOk r z
        | _ => false
      | _ => false

/-- Whether the import policy of session `s` rejects the destination. -/
def rejectsDst (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some P => match P.statements.toList with
    | st :: _ => rejStmt c FatTree.dst 255 st
    | [] => false
  | none => false

/-! ## The checks -/

/-- Checks that do not need `theU`. -/
def checkBasic (N : Network) : Bool :=
  N.stepCheck && N.routers.all fwdRouterB &&
  (List.finRange N.size).all (fun i => N.routers[i].index == i.val) &&
  N.routers.all (fun r => r.externalPeers.all fun e => rejectsDst r.config e.2) &&
  N.routers.all (fun r => r.bgp.isSome)

/-- The block checks. -/
def checkBlock (N : Network) : Bool :=
  N.routers.all (N.blockRouterCheck blk U fun _ _ => #[])

/-- Valley-free routes. -/
def checkVF (N : Network) : Bool :=
  (List.finRange N.size).all fun i => (U i).all fun r => !blk r.network || vfB N i r

/-- Each router but the root has a live link from a router of smaller depth. -/
def checkLive (N : Network) : Bool :=
  (List.finRange N.size).all fun i => i.val == root ||
    N.routers[i].bgpLinks.any fun l =>
      l.sender < N.size && depthOf N l.sender < depthOf N i && linkLive N N.routers[i] l

/-- The root originates the destination and imports no route for it. -/
def checkRoot (N : Network) : Bool :=
  match N.routers[root]? with
  | none => false
  | some r =>
    match r.bgp with
    | none => false
    | some p =>
      r.announcements.isEmpty && p.aggregates.isEmpty && r.externalPeers.isEmpty &&
      r.base.any (fun c => blk c.network && !c.nonRouting) &&
      r.bgpLinks.all (fun l => rejectsDst r.config l.session) &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (U root).all fun y => !blk y.network || y.nonRouting ||
            match Bgp.redistribute r.config p pol mech y with
            | .ok (some _) => true
            | _ => false
        | none => false

end FatTree.Open.K20.Trial
