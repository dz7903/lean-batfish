import experiments.fattree.runs.trial.Graph

/-!
# The checks of `Hyps`, by computation
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree
  IndexedCBGraph

section
variable (N : Network) (U Rr : Nat → Array Route) (e00 : Fin N.size)

/-- The route router `k` sends over link `l` into `v` and `v` imports, from `x`. -/
def throughB (v : Fin N.size) (l : BgpLink) (k : Router) (x : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some ex) => match Bgp.importRoute N.routers[v].config l.session ex with
    | .ok (some z) => (Rr v).contains z
    | _ => false
  | _ => false

def edgeOkB (v : Fin N.size) (l : BgpLink) : Bool :=
  v != e00 && l.sender != v.val && N.routers[v].bgp.isSome &&
  (match N.routers[l.sender]? with | some k => k.bgp.isSome | none => false) &&
  !l.session.reverse.additionalPaths &&
  (U l.sender).all fun x => !(x.network == dst) || !x.isBgpRoute ||
    match N.routers[l.sender]? with
    | some k => throughB N Rr v l k x
    | none => false

def edgesL : List (Edge N.size Bool) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if edgeOkB N U Rr e00 v l then some ⟨⟨l.sender, h⟩, true, v, [false], true⟩ else none
    else none

def idxB : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

def blockB : Bool :=
  (List.finRange N.size).all fun i => N.blockRouterCheck blk U menu N.routers[i]

def fwdB : Bool := (List.finRange N.size).all fun i => fwdRouterB N.routers[i]

def connB : Bool :=
  (List.finRange N.size).all fun v => (Rr v).all fun z => match z.nextHop with
    | .ip nh => (List.finRange 33).any fun len => N.routers[v].base.any fun c =>
        !c.nonRouting && c.network == Prefix.make nh len
    | _ => true

def baseB : Bool :=
  (List.finRange N.size).all fun v => N.routers[v].base.all fun c =>
    !(c.network == dst) || (v == e00 && !c.nonRouting && c.admin == 0 && c.metric == 0)

def uBgpB : Bool :=
  (List.finRange N.size).all fun v => v == e00 || (U v).all fun r =>
    !(r.network == dst) || (r.isBgpRoute && !r.nonRouting)

def mpB : Bool :=
  (List.finRange N.size).all fun v => match N.routers[v].bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => true

def ePolB : Bool :=
  match N.routers[e00].bgp with
  | some p => p.aggregates.isEmpty && (bgpOrigination N.routers[e00].config p).any fun (name, mech) =>
      match name.bind N.routers[e00].config.routingPolicies.find? with
      | some pol => N.routers[e00].base.any fun c => c.network == dst &&
          match Bgp.redistribute N.routers[e00].config p pol mech c with
          | .ok (some _) => true
          | _ => false
      | none => false
  | none => false

def eB : Bool :=
  N.routers[e00].announcements.isEmpty && N.routers[e00].config.exportBgpFromBgpRib &&
  ((U e00).all fun x => !(x.network == dst) || !(x.nonRouting || x.isBgpRoute) ||
    (x.isBgpRoute && x.bgp.map (·.receivedFrom) == some .self)) &&
  N.routers[e00].bgpLinks.all fun l => match N.routers[l.sender]? with
    | some k => inU blk (U l.sender) (sendFitsB blk ((U e00).filter (·.isBgpRoute)) k
        l.session.reverse N.routers[e00].config l.session)
    | none => true

def vfAllB : Bool :=
  (List.finRange N.size).all fun i => (U i).all fun r => !(r.network == dst) || vfB N i r

def chainsB : Bool :=
  let R := rootsL N e00
  let E := edgesL N U Rr e00
  let S := Search.make R E
  (List.finRange N.size).all fun v => chainsOk R E 0 v true (S.findChains 1 v true)

end

end FatTree.Irregular.K12.Sol
