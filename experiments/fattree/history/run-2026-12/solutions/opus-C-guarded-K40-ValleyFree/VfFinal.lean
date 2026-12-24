import experiments.fattree.runs.trial.Vf
import experiments.fattree.runs.trial.Checks

/-!
# Valley-free routes from the interfaces (not finished)

What remains of the proof: a route in a router's interface is valley-free. `edge0_0`'s routes
are done (their path is empty). For the other roles what is missing is to cut a rendering that
matches the role's regular expression into its ASes; `Vf.lean` has the other pieces (the tiers of
the fabric's AS numbers by computation, segments of a rendering without brackets are single
ASes). See `NOTES.md`.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

def tierOfRole : Role → Option Nat
  | .e00 | .e0 | .e => some 0
  | .a0 | .a => some 1
  | .c => some 2
  | .other => none

def tiersOk : Bool := (List.finRange network.size).all fun i =>
  decide (tier (hostOf network i) = tierOfRole (roleAt i.val))

theorem tiersOk_true : tiersOk = true := by native_decide

theorem tier_role (i : Fin network.size) : tier (hostOf network i) = tierOfRole (roleAt i.val) := by
  have h := tiersOk_true
  rw [tiersOk.eq_1, List.all_eq_true] at h
  exact of_decide_eq_true (h i (List.mem_finRange i))

theorem vf_empty (i : Fin network.size) (r : Route) (hp : r.asPath = #[])
    (ht : tier (hostOf network i) = some 0) : FatTree.ValleyFree network i r := by
  refine ⟨[0], ?_, ⟨[0], [], rfl, by decide, by decide⟩⟩
  unfold pathTiers
  rw [hp, ht]
  rfl

theorem vf_iface (i : Fin network.size) (r : Route) (h : Iface (roleAt i.val) r) :
    FatTree.ValleyFree network i r := by
  have ht := tier_role i
  revert h ht
  cases roleAt i.val with
  | e00 =>
    intro h ht
    obtain ⟨-, (⟨hb, -⟩ | ⟨a, ha, -, -, hre, -⟩)⟩ := h
    · exact vf_empty i r (by simp [Route.asPath, hb]) ht
    · exact vf_empty i r (by simp [Route.asPath, ha, (AsPath.render_eq_empty_iff _).mp hre]) ht
  | other => intro h; exact h.elim
  | _ => intro h ht; sorry

end FatTree.Guarded.K40.Sol
