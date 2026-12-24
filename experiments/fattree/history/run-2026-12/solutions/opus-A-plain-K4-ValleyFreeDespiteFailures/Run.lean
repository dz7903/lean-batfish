import experiments.fattree.runs.trial.Update

/-! Runs: the invariant at every time, and the liveness induction on distances. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem utdB_sound {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  unfold utdB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem valleyFree_of {i : Fin network.size} {r : Route} (h : valleyFreeB i r = true) :
    FatTree.ValleyFree network i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, utdB_sound h⟩
  · cases h

theorem req_of {i : Fin network.size} (hedge : FatTree.IsEdge network i) {x : RouterState}
    (hinv : Inv i x) (hg : G (dist i) x) :
    (∃ r, FatTree.Selects x r) ∧ ∀ r, FatTree.Selects x r → FatTree.ValleyFree network i r := by
  obtain ⟨⟨r, hr, hrn, _⟩, hlen⟩ := hg
  refine ⟨⟨r, hr, hrn⟩, ?_⟩
  rintro r' ⟨hr', hr'n⟩
  have hin : blk r'.network = true := blk_iff.mpr hr'n
  have hU : r' ∈ U i := (Every.ofKeeps hinv.1).2.2.1 r' hr' hin
  have hv := (facts i).valley
  unfold valleyB at hv
  have he : isEdgeB i = true := by unfold isEdgeB; exact beq_iff_eq.mpr hedge
  simp only [he, Bool.not_true, Bool.false_or, Array.all_eq_true_iff_forall_mem] at hv
  have := hv r' hU
  have hl : decide (dist i < plen r') = false := by
    have := hlen r' (Array.mem_append_left _ hr') hr'n
    simp; omega
  simp only [hin, hl, Bool.not_true, Bool.false_or] at this
  exact valleyFree_of this

section
variable (ψ : Schedule network.size) (env : network.system.Env)

abbrev run := network.system.run ψ env network.init

theorem inv_all (henv : ∀ t i, FatTree.Quiet network i (env t i)) :
    ∀ t i, Inv i (run ψ env t i) := by
  apply System.run_invariant_adm network.system (FatTree.Quiet network)
  · intro i
    exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every, Network.init]⟩
  · intro i Y x hx hY
    have hx : x = #[] := hx
    subst hx
    exact inv_update i Y hY
  · exact henv

theorem run_active (henv : ∀ t i, FatTree.Quiet network i (env t i)) {t : Nat}
    {i : Fin network.size} (h : ψ.active (t + 1) i = true) :
    run ψ env (t + 1) i =
      network.system.update i (fun k => run ψ env (ψ.dataTime (t + 1) i k) k) #[] := by
  have he : env (t + 1) i = #[] := henv (t + 1) i
  refine (congrFun (System.run.eq_2 network.system ψ env network.init t) i).trans ?_
  simp only [h, ite_true, he]

theorem run_inactive {t : Nat} {i : Fin network.size} (h : ¬ ψ.active (t + 1) i = true) :
    run ψ env (t + 1) i = run ψ env t i := by
  refine (congrFun (System.run.eq_2 network.system ψ env network.init t) i).trans ?_
  simp only [h]
  rfl

/-- What every update from time `T` on gives holds eventually forever. -/
theorem eventually_from {Q : RouterState → Prop} {i : Fin network.size} {T : Nat}
    (h : ∀ t, T ≤ t → ψ.active (t + 1) i = true → Q (run ψ env (t + 1) i))
    (hlive : ψ.Live i) : ∃ T', ∀ t, T' ≤ t → Q (run ψ env t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T
  refine ⟨t', fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_ge t t' with hlt | ht
    · have : t' = t + 1 := by omega
      subst this
      exact h t (by omega) hact
    by_cases ha : ψ.active (t + 1) i = true
    · exact h t (by omega) ha
    · rw [run_inactive ψ env ha]; exact ih ht

/-- What holds of router `k` eventually forever is what router `i` eventually reads of it, when
the link works. -/
theorem fresh_read {P : RouterState → Prop} {i k : Fin network.size} (hf : ψ.Fresh i k)
    {T : Nat} (hT : ∀ t, T ≤ t → P (run ψ env t k)) :
    ∃ T', ∀ s, T' ≤ s → P (run ψ env (ψ.dataTime s i k) k) := by
  obtain ⟨T', hT'⟩ := hf T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

end

end FatTree.Plain.K4.Sol
