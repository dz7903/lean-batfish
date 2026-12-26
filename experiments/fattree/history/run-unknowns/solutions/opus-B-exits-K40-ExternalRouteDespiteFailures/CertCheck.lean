import experiments.fattree.runs.trial.Cert

/-! # The certificates, checked by evaluation -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model

/-- The tenant lists the theorem allows: one or two tenants among the 8. -/
def tenantLists : List (List Nat) :=
  (List.range' 1 8).map (fun t => [t]) ++
    (List.range' 1 8).flatMap fun t => (List.range' 1 8).map fun t' => [t, t']

theorem noSelfLinks_eq : noSelfLinks = true := by native_decide

theorem certAll_eq : tenantLists.all certAll = true := by native_decide

theorem mem_tenantLists {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) : S ∈ tenantLists := by
  match S, hne, h2 with
  | [t], _, _ =>
    have := hS t (by simp)
    simp only [tenantLists, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_flatMap]
    exact .inl ⟨t, by omega, rfl⟩
  | [t, t'], _, _ =>
    have h1 := hS t (by simp)
    have h2 := hS t' (by simp)
    simp only [tenantLists, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_flatMap]
    exact .inr ⟨t, by omega, t', by omega, rfl⟩
  | _ :: _ :: _ :: _, _, h => simp at h

theorem cert {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (e : Fin n) (he : FatTree.IsEdge network e) : certOk (op S) e (pick S e) = true := by
  have h := List.all_eq_true.mp certAll_eq S (mem_tenantLists hS hne h2)
  simp only [certAll, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact (h e).resolve_left (fun h => h he)

end FatTree.Exits.K40.Trial
