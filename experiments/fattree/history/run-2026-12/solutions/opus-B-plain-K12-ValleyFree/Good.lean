import experiments.fattree.runs.trial.Defs

/-! # Good routes stay good across a link -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model

theorem length_prepend (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, Array.filter_append, AsSet.single]
  omega

/-- The tier of one segment of an AS path, as `pathTiers` reads it. -/
def segTier (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

theorem pathTiers_eq (i : Fin N.size) (r : Route) :
    pathTiers N i r = (r.asPath.toList.reverse.mapM segTier).bind
      (fun ts => (tier (hostOf N i)).map (ts ++ [·])) := by
  show (do let ts ← r.asPath.toList.reverse.mapM segTier; let t ← tier (hostOf N i); pure (ts ++ [t])) = _
  cases r.asPath.toList.reverse.mapM segTier <;> cases tier (hostOf N i) <;> rfl

theorem pathTiers_prepend {v k : Fin N.size} {a : Nat} {r c : Route} {ts : List Nat} {tk tv : Nat}
    (hc : c.asPath = #[AsSet.single a] ++ r.asPath)
    (hr : pathTiers N k r = some (ts ++ [tk])) (hk : tier (hostOf N k) = some tk)
    (ha : tierOfAs N a = some tk) (hv : tier (hostOf N v) = some tv) :
    pathTiers N v c = some (ts ++ [tk] ++ [tv]) := by
  rw [pathTiers_eq] at hr ⊢
  rw [hk] at hr
  rw [hc, hv]
  cases hm : r.asPath.toList.reverse.mapM segTier with
  | none => rw [hm] at hr; simp at hr
  | some ts' =>
    rw [hm] at hr
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hr
    have hts : ts' = ts := by
      have := congrArg List.dropLast hr
      simpa using this
    subst hts
    have hs : segTier (AsSet.single a) = some tk := by simp [segTier, AsSet.single, ha]
    simp [Array.toList_append, List.reverse_append, List.mapM_append, hm, hs]

theorem good_step {v k : Fin N.size} {a : Nat} (hd : dist v ≤ dist k + 1)
    (htier : tierOfAs N a = tier (hostOf N k)) (hdas : dAS a = dist k)
    (hT : dist v = dist k + 1 → ∃ tv, tier (hostOf N v) = some tv ∧ T v = T k ++ [tv])
    {r c : Route} (hc : c.asPath = #[AsSet.single a] ++ r.asPath) (hg : goodB k r = true) :
    goodB v c = true := by
  have hlen : c.asPath.length = r.asPath.length + 1 := by rw [hc, length_prepend]
  unfold goodB at hg ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_iff_eq] at hg ⊢
  obtain ⟨hk, hg⟩ := hg
  refine ⟨by omega, ?_⟩
  by_cases heq : c.asPath.length = dist v
  · right
    have hrk : r.asPath.length = dist k := by omega
    have hvk : dist v = dist k + 1 := by omega
    have hg := hg.resolve_left (by omega)
    obtain ⟨hpt, hall⟩ := hg
    obtain ⟨tv, htv, hTv⟩ := hT hvk
    -- `T k` ends with the tier of `k`.
    have hpt' := hpt
    rw [pathTiers_eq] at hpt'
    cases htk : tier (hostOf N k) with
    | none => rw [htk] at hpt'; simp at hpt'
    | some tk =>
      obtain ⟨ts, hts⟩ : ∃ ts, T k = ts ++ [tk] := by
        rw [htk] at hpt'
        cases hm : r.asPath.toList.reverse.mapM segTier with
        | none => rw [hm] at hpt'; simp at hpt'
        | some ts' =>
          rw [hm] at hpt'
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hpt'
          exact ⟨ts', hpt'.symm⟩
      rw [hts] at hpt
      refine ⟨?_, ?_⟩
      · rw [pathTiers_prepend hc hpt htk (htier.trans htk) htv, hTv, hts]
      · rw [hc]
        simp only [Array.all_append, Bool.and_eq_true, Array.all_eq_true'] at hall ⊢
        refine ⟨?_, fun s hs => ?_⟩
        · simp [AsSet.single, hdas]; omega
        · have := hall s hs
          simp only [Array.all_eq_true', decide_eq_true_eq] at this ⊢
          intro x hx; have := this x hx; omega
  · exact Or.inl heq

end FatTree.Plain.Trial
