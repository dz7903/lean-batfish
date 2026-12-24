import experiments.fattree.runs.trial.VFCheck

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt


theorem mapM_single (f : AsSet → Option Nat) (hf : ∀ a, f (AsSet.single a) = tierOfAs network a)
    (l : List Nat) : (l.map AsSet.single).mapM f = l.mapM (tierOfAs network) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mapM_cons, ih, hf]

/-- A route whose AS path the regex of the role of router `i` finds is valley-free at `i`. -/
theorem valleyFree_of_find {i : Fin network.size} {r : Route}
    (h : Regex.find (roleRe (roleOf i.val)) r.asPath.render = true) : ValleyFree network i r := by
  have hok := roleOk_all (roleOf i.val)
  simp only [roleOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hform, hall⟩ := hok
  have hw := mem_words_of_find (AsPath.plain_render r.asPath) (by simpa [Bool.and_eq_true] using hform) h
  have hv := hall _ hw
  unfold vfB at hv
  split at hv
  · rename_i ns hns
    split at hv
    · rename_i ts hts
      refine ⟨ts ++ [roleTier (roleOf i.val)], ?_, upThenDown_of_utd hv⟩
      unfold pathTiers
      rw [toList_of_parse hns, ← List.map_reverse, mapM_single _ (fun a => by simp only [AsSet.single, List.toList_toArray]), hts, tier_roleOf i]
      rfl
    · cases hv
  · cases hv

set_option linter.constructorNameAsVariable false in
/-- A route in the interface of the role of router `i` is valley-free at `i`. -/
theorem valleyFree_of_PR {i : Fin network.size} {r : Route} (h : PR (roleOf i.val) r) :
    ValleyFree network i r := by
  apply valleyFree_of_find
  generalize hro : roleOf i.val = ro at h
  cases ro <;> simp only [PR, PB, PN, roleRe] at h ⊢
  case e00 =>
    rcases h with ⟨hb, _⟩ | ⟨a, hb, _, _, hre, _⟩
    · simp only [Route.asPath, hb, Option.map_none, Option.getD_none, AsPath.render_nil]
      exact reE00_empty
    · simp only [Route.asPath, hb, Option.map_some, Option.getD_some]; rw [hre]; exact reE00_empty
  all_goals
    obtain ⟨a, hb, _, _, hre, _⟩ := h
    simp only [Route.asPath, hb, Option.map_some, Option.getD_some]; exact hre

end FatTree.Guarded.K20.Sol
