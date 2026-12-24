import experiments.fattree.runs.trial.Run

/-! Liveness, and the property. -/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {N : Network}

theorem all_eventually {n : Nat} {Q : Fin n → Nat → Prop}
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) : ∃ T, ∀ t, T ≤ t → ∀ i, Q i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

theorem rankN_fin (k : Fin N.size) : rankN N k.val = rank N.routers[k] := by
  unfold rankN
  rw [Array.getElem?_eq_getElem k.isLt]
  rfl

section
variable (hC : Checks N) (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
  (henv : ∀ t i, FatTree.Quiet N i (env t i))
include hC hψ henv

theorem res_eventually (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Res N i (N.system.run ψ env N.init t i) :=
  eventually hC ψ hψ env henv i (Res N i) (fun _ => True) 0 (fun _ _ => trivial)
    (fun Y _ _ => res_update hC i Y)

theorem conn_eventually (i : Fin N.size) (hi : i.val = originIdx) :
    ∃ T, ∀ t, T ≤ t → conn ∈ (N.system.run ψ env N.init t i).main :=
  eventually hC ψ hψ env henv i (fun x => conn ∈ x.main) (fun _ => True) 0 (fun _ _ => trivial)
    (fun Y hP _ => conn_update hC i hi Y hP)

theorem hasDst_eventually :
    ∀ n (i : Fin N.size), rank N.routers[i] ≤ n →
      ∃ T, ∀ t, T ≤ t → HasDst N i (N.system.run ψ env N.init t i) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i hin
    by_cases hi : N.routers[i].index = originIdx
    · have hi' : i.val = originIdx := by rw [← index_eq hC.idx]; exact hi
      obtain ⟨T0, h0⟩ := conn_eventually hC ψ hψ env henv i hi'
      obtain ⟨T1, h1⟩ := read_after ψ hψ env i i (fun x => conn ∈ x.main) T0 h0
      exact eventually hC ψ hψ env henv i (HasDst N i) (fun Y => conn ∈ (Y i).main) T1 h1
        (fun Y hP hc => hasDst_origin hC i hi' hP hc)
    · obtain ⟨k, hk, hupd⟩ := hasDst_parent hC i hi
      rw [rankN_fin] at hk
      obtain ⟨Tk, hTk⟩ := ih (rank N.routers[k]) (by omega) k (Nat.le_refl _)
      obtain ⟨Tr, hTr⟩ := res_eventually hC ψ hψ env henv i
      obtain ⟨T1, h1⟩ := read_after ψ hψ env i i (Res N i) Tr hTr
      obtain ⟨T2, h2⟩ := read_after ψ hψ env i k (HasDst N k) Tk hTk
      exact eventually hC ψ hψ env henv i (HasDst N i) (fun Y => Res N i (Y i) ∧ HasDst N k (Y k))
        (max T1 T2) (fun s hs => ⟨h1 s (by omega), h2 s (by omega)⟩)
        (fun Y hP hc => hupd Y hP hc.1 hc.2)

end

theorem vf_of_vfB {i : Fin N.size} {r : Route} (h : vfB N i r = true) : FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    refine ⟨l, hl, ?_⟩
    unfold upDownB at h
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, _, h1, h2⟩ := h
    exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩
  · cases h

theorem main (hC : Checks N) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.ValleyFree.Requirement N) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := all_eventually (fun i =>
    hasDst_eventually hC ψ hψ env henv (rank N.routers[i]) i (Nat.le_refl _))
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hcand, _⟩ := hT t ht i
    unfold candB at hcand
    simp only [Bool.and_eq_true, beq_iff_eq] at hcand
    exact ⟨b, hb, hcand.1⟩
  · intro r hr
    obtain ⟨hrb, hrn⟩ := hr
    have hU : r ∈ UDf i.val := (Every.ofKeeps (inv_run hC ψ env henv t i)).2.2.1 r hrb
      (show blkD r.network = true by simp [blkD, hrn])
    have hv := hC.vf
    simp only [c_vf, List.all_eq_true, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne,
      ne_eq] at hv
    rcases hv i (List.mem_finRange i) r hU with h | h
    · exact absurd hrn h
    · exact vf_of_vfB h

end FatTree.Irregular.K20.Sol
