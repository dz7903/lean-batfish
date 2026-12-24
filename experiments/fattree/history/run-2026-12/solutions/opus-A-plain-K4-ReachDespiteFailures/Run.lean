import experiments.fattree.runs.trial.StepG

/-! # Runs: `G` spreads from the root along working links -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

section
variable (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i))

abbrev R (t : Nat) : Fin N.size → RouterState := N.system.run ψ env N.init t

theorem run_succ (t : Nat) (i : Fin N.size) :
    R ψ env (t + 1) i = if ψ.active (t + 1) i then
      N.system.update i (fun k => R ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else R ψ env t i := by
  have h : N.system.run ψ env N.init (t + 1) = fun i => if ψ.active (t + 1) i then
      N.system.update i (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else N.system.run ψ env N.init t i := by
    exact System.run.eq_2 _ _ _ _ t
  exact congrFun h i

include henv in
theorem keeps_run (t : Nat) : Keeps (R ψ env t) := fun k =>
  System.run_invariant_adm N.system (Quiet N) (fun i x => KeepsBlock blk (UU i) x) N.init
    (fun _ => keepsBlock_empty)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact keeps_update i Y hY) ψ env henv t k

include henv in
theorem run_active {s : Nat} {i : Fin N.size} (ha : ψ.active (s + 1) i = true) :
    R ψ env (s + 1) i = N.system.update i (fun k => R ψ env (ψ.dataTime (s + 1) i k) k) #[] := by
  rw [run_succ, if_pos ha]
  have : env (s + 1) i = #[] := henv _ _
  rw [this]

include henv in
theorem W_run {s : Nat} {i : Fin N.size} (ha : ψ.active (s + 1) i = true) :
    ∀ t, s + 1 ≤ t → W i (R ψ env t i) := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rw [Nat.add_zero, run_active ψ env henv ha]; exact W_update _ _
  | succ d ih =>
    have ih := ih (by omega)
    rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega]
    rw [run_succ]
    split
    · rw [henv _ i]; exact W_update _ _
    · exact ih

theorem stable_of {i : Fin N.size} (P : RouterState → Prop) (hlive : ψ.Live i) (T : Nat)
    (hP : ∀ s, T ≤ s → ψ.active (s + 1) i = true → P (R ψ env (s + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → P (R ψ env t i) := by
  obtain ⟨t1, hT, ha⟩ := hlive T
  obtain ⟨s, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
  refine ⟨s + 1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => exact hP s (by omega) ha
  | succ d ih =>
    have ih := ih (by omega)
    rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega]
    by_cases ha' : ψ.active (s + 1 + d + 1) i = true
    · exact hP _ (by omega) ha'
    · rw [run_succ, if_neg ha']; exact ih

include henv in
theorem good_root (hlive : ψ.Live rootF) (hfr : ψ.Fresh rootF rootF) :
    ∃ T, ∀ t, T ≤ t → G root (R ψ env t rootF) := by
  obtain ⟨t1, _, ha⟩ := hlive 0
  obtain ⟨s1, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
  obtain ⟨T1, hT1⟩ := hfr (s1 + 1)
  refine stable_of ψ env _ hlive T1 fun s hs ha' => ?_
  rw [run_active ψ env henv ha']
  exact G_root _ (fun k => keeps_run ψ env henv _ k) (W_run ψ env henv ha _ (hT1 _ (by omega)))

include henv in
theorem good_child (v : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks)
    (hd : dist l.sender + 1 = dist v) (hlt : l.sender < N.size)
    (hu : ∃ T, ∀ t, T ≤ t → G l.sender (R ψ env t ⟨l.sender, hlt⟩))
    (hlive : ψ.Live v) (hfv : ψ.Fresh v v) (hfu : ψ.Fresh v ⟨l.sender, hlt⟩) :
    ∃ T, ∀ t, T ≤ t → G v (R ψ env t v) := by
  obtain ⟨t1, _, ha⟩ := hlive 0
  obtain ⟨s1, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
  obtain ⟨T1, hT1⟩ := hfv (s1 + 1)
  obtain ⟨Tu, hTu⟩ := hu
  obtain ⟨T2, hT2⟩ := hfu Tu
  refine stable_of ψ env _ hlive (T1 + T2) fun s hs ha' => ?_
  rw [run_active ψ env henv ha']
  refine G_child v l hl hd _ (fun k => keeps_run ψ env henv _ k) ?_ (W_run ψ env henv ha _ (hT1 _ (by omega)))
  rw [states_lt _ hlt]
  exact hTu _ (hT2 _ (by omega))

include henv in
theorem good_chain (a b : Nat) (hlive : ∀ i, ψ.Live i) (hself : ∀ v, ψ.Fresh v v)
    (hfresh : ∀ u v : Fin N.size, failedB a b u v = false → ψ.Fresh v u) :
    ∀ n (v : Fin N.size), chainB a b n v = true → ∃ T, ∀ t, T ≤ t → G v (R ψ env t v) := by
  have hroot : ∀ v : Fin N.size, v.val = root → ∃ T, ∀ t, T ≤ t → G v (R ψ env t v) := by
    intro v hv
    have : v = rootF := Fin.ext hv
    subst this
    exact good_root ψ env henv (hlive _) (hself _)
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [chainB, beq_iff_eq] at hv
    exact hroot v hv
  | succ n ih =>
    intro v hv
    simp only [chainB, Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true'] at hv
    rcases hv with hv | ⟨l, hl, ⟨hd, hf⟩, hc⟩
    · exact hroot v hv
    · rw [getElem!_fin v] at hl
      obtain ⟨p, _, F⟩ := local_facts' v
      obtain ⟨_, _, k, hk⟩ := F.links l hl
      obtain ⟨hlt, _⟩ := of_get? hk
      have hgu := ih ⟨l.sender, hlt⟩ hc
      exact good_child ψ env henv v l hl (by simpa using hd) hlt hgu (hlive v) (hself v)
        (hfresh ⟨l.sender, hlt⟩ v hf)

end

end FatTree.Plain.K4.Sol
