import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Prefixes
import experiments.fattree.runs.trial.Defs

/-!
# Good routes, by their communities in `Kc`
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem tier_cases (v : Fin n) : tierOf v < 4 := by
  unfold tierOf tier
  repeat' split
  all_goals simp

theorem kap_tenant : ∀ S ∈ allS, ∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], ∀ x ∈ [0, 1, 2, 3],
    kap S x (tenantTag t) = decide (t ∈ S) := by decide

theorem kap_ext : ∀ S ∈ allS, ∀ x ∈ [0, 1, 2, 3], kap S x externalTag = true := by decide

theorem kap_down : ∀ S ∈ allS, ∀ x ∈ [0, 1, 2, 3], kap S x downTag = decide (x < 2) := by decide

theorem kap_noExport : ∀ S ∈ allS, ∀ x ∈ [0, 1, 2, 3], kap S x Bgp.noExport = false := by decide

theorem kap_noAdvertise : ∀ S ∈ allS, ∀ x ∈ [0, 1, 2, 3], kap S x Bgp.noAdvertise = false := by decide

theorem mem_Kc (c : Community) :
    c ∈ Kc ↔ (∃ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], c = tenantTag t) ∨ c = downTag ∨ c = externalTag ∨
      c = Bgp.noExport ∨ c = Bgp.noAdvertise := by
  simp only [Kc, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (⟨t, ht, rfl⟩ | h)
    · left; exact ⟨t + 1, by simp; omega, rfl⟩
    · right; exact h
  · rintro (⟨t, ht, rfl⟩ | h)
    · left; exact ⟨t - 1, by omega, by congr 1; omega⟩
    · right; exact h

theorem tier_mem (v : Fin n) : tierOf v ∈ [0, 1, 2, 3] := by
  have := tier_cases v
  simp; omega

theorem communitiesOf_eq (r : Route) : communitiesOf r = r.communities := rfl

/-- A good route's communities in `Kc` are those of `kap`. -/
theorem good_kap {S : List Nat} (hS : S ∈ allS) {v : Fin n} {r : Route} (h : Good S v r) :
    ∀ c ∈ Kc, r.communities.contains c = kap S (tierOf v) c := by
  obtain ⟨_, _, _, hext, hten, hdown, hne, hna, _⟩ := h
  simp only [communitiesOf_eq] at hext hdown hne hna
  intro c hc
  have ht := tier_mem v
  rcases (mem_Kc c).mp hc with ⟨t, htm, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [kap_tenant S hS t htm _ ht]
    have := hten t (by simp at htm; omega) (by simp at htm; omega)
    rw [Bool.eq_iff_iff]; simpa [communitiesOf_eq] using this
  · rw [kap_down S hS _ ht, Bool.eq_iff_iff]; simpa using hdown
  · rw [kap_ext S hS _ ht, hext]
  · rw [kap_noExport S hS _ ht, hne]
  · rw [kap_noAdvertise S hS _ ht, hna]

/-- A route whose communities in `Kc` are those of `kap` has the communities of a good route. -/
theorem kap_good {S : List Nat} (hS : S ∈ allS) {v : Fin n} {r : Route}
    (h : ∀ c ∈ Kc, r.communities.contains c = kap S (tierOf v) c) :
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r ∧
    ((communitiesOf r).contains downTag = true ↔ tierOf v < 2) ∧
    (communitiesOf r).contains Bgp.noExport = false ∧
    (communitiesOf r).contains Bgp.noAdvertise = false := by
  have ht := tier_mem v
  simp only [communitiesOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ ((mem_Kc _).mpr (.inr (.inr (.inl rfl)))), kap_ext S hS _ ht]
  · intro t h1 h8
    have htm : t ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
    show (communitiesOf r).contains _ = true ↔ _
    rw [communitiesOf_eq, h _ ((mem_Kc _).mpr (.inl ⟨t, htm, rfl⟩)), kap_tenant S hS t htm _ ht]
    simp
  · rw [h _ ((mem_Kc _).mpr (.inr (.inl rfl))), kap_down S hS _ ht]; simp
  · rw [h _ ((mem_Kc _).mpr (.inr (.inr (.inr (.inl rfl))))), kap_noExport S hS _ ht]
  · rw [h _ ((mem_Kc _).mpr (.inr (.inr (.inr (.inr rfl))))), kap_noAdvertise S hS _ ht]

end FatTree.Exits.K20.Trial
