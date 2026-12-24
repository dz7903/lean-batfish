import experiments.fattree.runs.trial.Defs
import LeanBatfishLib.Smt.FindBridge
/-!
# What the interfaces say about a route
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A route of an interface is a BGP route, or `edge0_0`'s connected route. -/
theorem P_bgp {v : Nat} {x : Route} (h : P v x) :
    (x.bgp = none ∧ x.generated = false ∧ v = 12) ∨ (x.bgp.isSome = true ∧ x.generated = false) := by
  rcases hb : x.bgp with _ | b
  · have hr : x.asPath.render = "" := by simp [Route.asPath, hb, render_empty]
    left
    unfold P at h
    split at h <;> simp_all [Pb12, RfSelf]
  · right
    refine ⟨rfl, ?_⟩
    unfold P at h
    split at h <;> simp_all [Pb12]

theorem Pb12_bgp {x : Route} (h : Pb12 x) : x.bgp.isSome = true ∧ x.generated = false := by
  obtain ⟨-, -, hg, -, hrf⟩ := h
  refine ⟨?_, hg⟩
  unfold RfSelf at hrf
  cases hb : x.bgp <;> simp_all

theorem P_of_Pk {v : Nat} {x : Route} (h : Pk v x) : P v x := by
  unfold Pk at h
  split at h
  · subst_vars; exact Or.inr h
  · exact h

theorem P_nonRouting {v : Nat} {x : Route} (h : P v x) (hv : v ≠ 12) : x.nonRouting = false := by
  unfold P at h
  split at h <;> simp_all

theorem origin_parse : Regex.parse "(^| )4200000200$" = .ok (re% "(^| )4200000200$") :=
  parse_of_parsesTo (by native_decide)

/-- The paths the interfaces allow end at `edge0_0`, by the solver. -/
theorem P_origin {v : Nat} {x : Route} (h : P v x) : FromOrigin x := by
  unfold FromOrigin
  by_cases hv : v = 12
  · subst hv
    left
    rcases h with ⟨hb, -⟩ | ⟨hr, -⟩
    · simp [Route.asPath, hb, render_empty]
    · exact hr
  · right
    refine ⟨_, origin_parse, ?_⟩
    unfold P at h
    split at h
    all_goals first
      | exact absurd rfl hv
      | exact h.elim
      | (have h1 := h.1
         generalize x.asPath.render = s at h1 ⊢
         crush)

end FatTree.Open.K4.Proof
