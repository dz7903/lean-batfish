import experiments.fattree.runs.trial.Cand

/-! Runs: the invariant, and liveness along the ranks. -/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- The computed checks a network passes. -/
structure Checks (N : Network) : Prop where
  idx : c_index N = true
  blk : c_blockD N = true
  simple : c_simple N = true
  misc : c_misc N = true
  base : c_base N = true
  origin : c_origin N = true
  sel : c_sel N = true
  par : c_par N = true
  vf : c_vf N = true
  step : N.stepCheck = true

variable {N : Network}

theorem conn_of_step (hC : Checks N) (i : Fin N.size) (hi : i.val = originIdx)
    {Y : Fin N.size → RouterState} (hP : Inv N Y) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : conn ∈ st.main := by
  have h0 := hC.origin
  unfold c_origin at h0
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.all_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h0
  obtain ⟨⟨⟨⟨_, hU⟩, hcn⟩, hcnr⟩, hr⟩ := h0
  rw [show N.routers[originIdx]? = some N.routers[i] by
    rw [← hi]; exact Array.getElem?_eq_getElem i.isLt] at hr
  simp only [Bool.and_eq_true] at hr
  have hbase : conn ∈ N.routers[i].base := by simpa using hr.1
  have hmain := main_form hC.simple hC.misc i h
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    (rs := N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨conn, Array.mem_append_left _ hbase, rfl, hcnr⟩
  rw [← hmain] at hy
  have hkeep := step_keeps hC.idx hC.blk i hP h
  have hyU : y ∈ UDf i.val :=
    (Every.ofKeeps hkeep).1 y hy (show blkD y.network = true by simp [blkD, hyn, hcn])
  have hynr : y.nonRouting = false := by
    rw [hmain] at hy
    unfold mainRib LeanBatfish.bestBy at hy
    have := (Array.mem_filter.mp (Array.mem_filter.mp (mem_dedup hy)).1).2
    simpa using this
  rw [hi] at hyU
  rcases hU y hyU with h1 | h1
  · rcases h1 with h1 | h1
    · exact absurd (hyn.trans hcn) h1
    · rw [hynr] at h1; cases h1
  · rw [← h1]; exact hy

theorem hasDst_origin (hC : Checks N) (i : Fin N.size) (hi : i.val = originIdx)
    {Y : Fin N.size → RouterState} (hP : Inv N Y) (hconn : conn ∈ (Y i).main) :
    HasDst N i (N.system.update i Y #[]) := by
  obtain ⟨st, h, hst⟩ := upd hC.step i Y
  rw [hst]
  refine hasDst_of_cand hC.idx hC.blk hC.simple hC.misc hC.sel i hP h ?_
  intro p cands hp hc
  rw [states_index hC.idx] at hc
  exact origin_cand hC.origin i hi hp hc hconn

theorem hasDst_parent (hC : Checks N) (i : Fin N.size) (hi : N.routers[i].index ≠ originIdx) :
    ∃ k : Fin N.size, rankN N k.val < rank N.routers[i] ∧
      ∀ Y : Fin N.size → RouterState, Inv N Y → Res N i (Y i) → HasDst N k (Y k) →
      HasDst N i (N.system.update i Y #[]) := by
  obtain ⟨k, hk, hc⟩ := parent_cand hC.idx hC.misc hC.par i hi
  refine ⟨k, hk, fun Y hP hres hd => ?_⟩
  obtain ⟨st, h, hst⟩ := upd hC.step i Y
  rw [hst]
  exact hasDst_of_cand hC.idx hC.blk hC.simple hC.misc hC.sel i hP h (hc Y hres hd)

theorem res_update (hC : Checks N) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Res N i (N.system.update i Y #[]) := by
  obtain ⟨st, h, hst⟩ := upd hC.step i Y
  rw [hst]
  exact res_of_step hC.simple hC.misc hC.base i h

theorem conn_update (hC : Checks N) (i : Fin N.size) (hi : i.val = originIdx)
    (Y : Fin N.size → RouterState) (hP : Inv N Y) : conn ∈ (N.system.update i Y #[]).main := by
  obtain ⟨st, h, hst⟩ := upd hC.step i Y
  rw [hst]
  exact conn_of_step hC i hi hP h


/-! ## Runs -/

section
variable (hC : Checks N) (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
  (henv : ∀ t i, FatTree.Quiet N i (env t i))
include hC

include henv in
theorem inv_run : ∀ t, Inv N (N.system.run ψ env N.init t) := by
  intro t k
  refine N.system.run_invariant_adm (FatTree.Quiet N) (fun i x => KeepsBlock blkD (UDf i.val) x)
    N.init (fun i => keepsBlock_empty) ?_ ψ env henv t k
  intro i Y x hx hY
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, h, hst⟩ := upd hC.step i Y
  rw [hst]
  exact step_keeps hC.idx hC.blk i hY h

include henv in
theorem run_succ (t : Nat) (i : Fin N.size) :
    N.system.run ψ env N.init (t + 1) i =
      if ψ.active (t + 1) i then
        N.system.update i (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) #[]
      else N.system.run ψ env N.init t i := by
  erw [System.run.eq_2]
  have : env (t + 1) i = #[] := henv (t + 1) i
  show (if ψ.active (t + 1) i = true then N.system.update i _ (env (t + 1) i) else _) = _
  erw [this]

include hψ henv in
theorem eventually (i : Fin N.size) (Q : RouterState → Prop)
    (C : (Fin N.size → RouterState) → Prop) (T : Nat)
    (hCr : ∀ s, T ≤ s → C (fun k => N.system.run ψ env N.init (ψ.dataTime s i k) k))
    (hQ : ∀ Y, Inv N Y → C Y → Q (N.system.update i Y #[])) :
    ∃ T', ∀ t, T' ≤ t → Q (N.system.run ψ env N.init t i) := by
  obtain ⟨t', ht', hact⟩ := hψ.1 i T
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = t' + m := ⟨t - t', by omega⟩
  clear ht
  induction m with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [run_succ hC ψ env henv, if_pos hact]
    exact hQ _ (fun k => inv_run hC ψ env henv _ k) (hCr _ (by omega))
  | succ m ih =>
    rw [show t' + (m + 1) = (t' + m) + 1 by omega, run_succ hC ψ env henv]
    split
    · exact hQ _ (fun k => inv_run hC ψ env henv _ k) (hCr _ (by omega))
    · exact ih

omit hC in
include hψ in
theorem read_after (i k : Fin N.size) (Q : RouterState → Prop) (T0 : Nat)
    (h : ∀ t, T0 ≤ t → Q (N.system.run ψ env N.init t k)) :
    ∃ T, ∀ s, T ≤ s → Q (N.system.run ψ env N.init (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hψ.2 i k T0
  exact ⟨T, fun s hs => h _ (hT s hs)⟩

end

end FatTree.Irregular.K20.Sol
