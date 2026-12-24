import experiments.fattree.runs.trial.Graph

/-!
# What `edge0_0` originates, by `route_vc`
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
theorem orig_vc : OrigVc := by
  intro x hnet hx p
  unfold origRun
  route_cases x
  all_goals simp only [IfP, Exportable, RoleP, DOWN, Route.asPath, Route.communities,
    Route.isBgpRoute, Option.map_some, Option.getD_some, Option.isSome_some, Option.map_none,
    Option.getD_none, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true, Bool.not_false, Bool.not_true] at hx hnet ⊢
  all_goals subst hnet
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
  all_goals first | (simp_all; done) | crush

set_option maxHeartbeats 0 in
theorem orig_exists : OrigExists := by
  intro x hnet hp hb hg p
  unfold origRun
  route_cases x
  all_goals simp only [reduceCtorEq] at hb
  subst hnet hp hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
  all_goals first | (simp_all; done) | crush

end FatTree.Open.K20.Sol
