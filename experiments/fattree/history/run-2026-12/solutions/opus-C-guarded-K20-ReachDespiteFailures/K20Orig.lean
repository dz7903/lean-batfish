import experiments.fattree.runs.trial.Glue
import experiments.fattree.spec.guarded.k20.Model

/-!
# The redistribution of `edge0_0` (20 pods)

`edge0_0` (configuration 300 of the snapshot) originates the destination by redistributing
its connected route through the policy Batfish makes of its `network` statements. The
verification conditions are proved by the solver (`route_vc`), for any configuration and BGP
process that agree with `edge0_0`'s on what the redistribution reads of them.
-/

namespace FatTree.GuardedProof.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP
open FatTree.Guarded.K20

/-- The name of the redistribution policy. -/
abbrev redist : String := "~BGP_REDISTRIBUTION_POLICY:default~"

theorem e0_give (c : Configuration) (p : BgpProcess)
    (huse : Policy.useOutputAttributesFor c = false) (hrid : p.routerId = ⟨2886729838⟩)
    (hadm : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[300]!).routingPolicies.find? redist = some pol)
    (x : Route) (hn : x.network = dst) (hp : x.protocol = .connected) (hb : x.bgp = none)
    (hg : x.generated = false) :
    Triple (Bgp.redistribute c p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  rw [dst_eq] at hn ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := x
  simp only at hn hp hb hg
  subst hn hp hb hg
  route_vc_prepare [Bgp.redistribute, Route.isBgpRoute, huse, hrid, hadm, Bgp.fromMainRib,
    Option.isSome_none]
  all_goals crush

theorem e0_orig (c : Configuration) (p : BgpProcess)
    (huse : Policy.useOutputAttributesFor c = false) (hrid : p.routerId = ⟨2886729838⟩)
    (hadm : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[300]!).routingPolicies.find? redist = some pol)
    (x : Route) (hn : x.network = dst) (hx : P0 x) :
    Triple (Bgp.redistribute c p pol .redistribute x) True
      (fun o => ∀ z, o = some z → QE0 z) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  rw [dst_eq] at hn
  obtain ⟨hg, hpath, hdown, hclean⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := x
  simp only at hn hg
  subst hn hg
  route_vc_prepare [Bgp.redistribute, Route.isBgpRoute, huse, hrid, hadm, Bgp.fromMainRib,
    Option.isSome_none, QE0, P0, Clean, down, Route.asPath, Route.communities]
  all_goals crush

end FatTree.GuardedProof.K20
