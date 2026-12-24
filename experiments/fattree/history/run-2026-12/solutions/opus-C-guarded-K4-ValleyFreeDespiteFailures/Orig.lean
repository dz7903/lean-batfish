import experiments.fattree.runs.trial.Interfaces

/-!
# Origination at `edge0_0`, by the solver

Redistributing the connected route of the destination gives a route within `edge0_0`'s
interface (`orig_deliver`, `orig_keep`).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.Do Std.WP

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- The redistribution policy of `edge0_0` turns its connected route for the destination into
a BGP route within its interface. -/
theorem orig_deliver (p : BgpProcess) (hrid : p.routerId = ⟨2886729734⟩) (hc : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (h : Pk .e00 true x) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Pk .e00 false z) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  route_cases x
  all_goals simp only [Pk, P, down, Option.some.injEq, forall_eq', exists_eq_left', reduceCtorEq,
      false_and, and_false, exists_false, true_and, and_true, ↓reduceIte,
      Bool.false_eq_true] at h hn
  all_goals split_ands_at_hyps
  all_goals subst_written
  all_goals simp only [Bgp.redistribute, hrid, hc]
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Pk, P, down]
  all_goals (try simp_all)
  all_goals crush

theorem Pk_false_P : ∀ (ρ : Role) (r : Route), Pk ρ false r → P ρ r := by
  intro ρ r h
  cases ρ <;> simp only [Pk] at h <;> try exact h
  simp only [P]
  split <;> simp_all

theorem Pk_eq_P : ∀ (ρ : Role) (b : Bool) (r : Route), ρ ≠ .e00 → Pk ρ b r = P ρ r := by
  intro ρ b r h
  cases ρ <;> cases b <;> first | rfl | exact absurd rfl h

theorem orig_keep (p : BgpProcess) (hrid : p.routerId = ⟨2886729734⟩) (hc : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (h : Pk .e00 true x) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Pk .e00 false z) (fun _ => True) :=
  LeanBatfish.Smt.triple_weaken (orig_deliver p hrid hc pol hpol x hn h) fun _ hz => hz

end FatTree.Guarded.K4.Proof
