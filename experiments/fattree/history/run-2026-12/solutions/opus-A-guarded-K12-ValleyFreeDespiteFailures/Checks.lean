import experiments.fattree.runs.trial.Data

/-! All the computed checks, evaluated once. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

def eOrig (r : Router) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => r.base.any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 &&
      (match Bgp.redistribute r.config p pol mech c with
       | .ok (some y) => blk y.network
       | _ => false)
    | none => false
  | none => false

def perRouter (N : Network) (i : Fin N.size) : Bool :=
  N.routers[i].index == i.val &&
  N.routers[i].bgpLinks.all (fun l => l.sender != i.val) &&
  (!(N.routers[i].base.all (outsideB blk ·.network)) ||
    (U i).all fun y => !blk y.network || y.nonRouting || (y.admin == 20 && y.metric == 0)) &&
  (i.val != E || eOrig N.routers[i])

def allChecks (N : Network) : Bool :=
  N.routers.all (N.blockRouterCheck blk U menu) && valleyCheck &&
  N.routers.all routerFacts && edgesCheck && N.stepCheck &&
  (List.finRange N.size).all (perRouter N) && decide (E < N.size)

theorem allChecks_ok : allChecks network = true := by native_decide

end FatTree.Guarded.K12.Trial
