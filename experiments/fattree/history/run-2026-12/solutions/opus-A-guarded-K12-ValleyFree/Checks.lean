import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.VF

/-! The checks computed on the network. -/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- The level of a router in the propagation of the destination, by its name. -/
def rank (N : Network) (j : Fin N.size) : Nat :=
  let h := N.routers[j].config.hostname
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" || h.startsWith "edge0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

def root : Nat := 108

/-- Router `j` gets the destination from neighbor `k` over link `l`. -/
def childLinkB (N : Network) (U : Nat → Array Route) (j k : Fin N.size) (l : BgpLink) : Bool :=
  decide (rank N k < rank N j) && N.routers[k].bgp.isSome &&
    (match N.routers[j].bgp with
      | some pj => !(Bgp.ribSettings pj).multipath
      | none => false) &&
    !l.session.reverse.additionalPaths &&
    N.routers[j].base.all (outsideB blk ·.network) &&
    (U k).all (fun r => r.network != FatTree.dst || (r.admin == 0 && !r.nonRouting) ||
      linkOkB N j N.routers[k] l r) &&
    (U j).all (fun r => r.network != FatTree.dst || (!r.nonRouting && r.admin == 20 && r.metric == 0))

def childB (N : Network) (U : Nat → Array Route) (j : Fin N.size) : Bool :=
  N.routers[j].bgpLinks.any fun l =>
    if h : l.sender < N.size then childLinkB N U j ⟨l.sender, h⟩ l else false

def origB (c : Configuration) (pj : BgpProcess) (x : Route) : Bool :=
  (bgpOrigination c pj).any fun (name, mech) =>
    match name.bind c.routingPolicies.find? with
    | some pol => match Bgp.redistribute c pj pol mech x with
      | .ok (some y) => y.network == FatTree.dst
      | _ => false
    | none => false

def rootB (N : Network) (U : Nat → Array Route) (j : Fin N.size) : Bool :=
  let r := N.routers[j]
  match r.bgp with
  | some pj =>
    r.config.exportBgpFromBgpRib && r.config.keepsAdmin && r.announcements.isEmpty &&
    pj.aggregates.isEmpty &&
    r.externalPeers.all (fun e => decide (1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
    r.bgpLinks.all (fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
    r.base.any (fun y => y.network == FatTree.dst && !y.nonRouting) &&
    (U j).all (fun x => x.network != FatTree.dst || x.nonRouting || origB r.config pj x) &&
    (U j).all (fun x => x.network != FatTree.dst ||
      (x.bgp.map (·.receivedFrom) == some .self) ||
      (x.admin == 0 && !x.nonRouting))
  | none => false

/-- The checks on one router. -/
def routerB (N : Network) (U : Nat → Array Route) (j : Fin N.size) : Bool :=
  N.routers[j].index == j.val &&
  N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[j] &&
  fwdRouterB N.routers[j] &&
  (U j).all (fun r => r.network != FatTree.dst || vfB N j r) &&
  (if j.val = root then rootB N U j && rank N j == 0 else childB N U j)

def allB (N : Network) (U : Nat → Array Route) : Bool := N.stepCheck && (List.finRange N.size).all (routerB N U)

end FatTree.Guarded.K12.Proof
