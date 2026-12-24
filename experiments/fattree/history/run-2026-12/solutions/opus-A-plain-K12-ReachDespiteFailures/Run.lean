import experiments.fattree.runs.trial.Liveness

/-!
# Runs: from one update to eventually forever
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

theorem run_succ {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat)
    (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

theorem run_succN {N : Network} (ψ : Schedule N.size) (env : N.system.Env)
    (X : Fin N.size → RouterState) (t : Nat) (i : Fin N.size) :
    N.system.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        N.system.update i (fun k => N.system.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else N.system.run ψ env X t i := run_succ N.system ψ env X t i

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem fwd_run (H : Hyp N P e0 C0 R0 D dA) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, env t i = #[]) (t : Nat) (i : Fin N.size) :
    AllFwd (N.system.run ψ env N.init t i) := by
  refine System.run_invariant_adm N.system (fun _ x => x = #[]) (fun _ x => AllFwd x) N.init
    (fun _ => allFwd_empty) ?_ ψ env henv t i
  intro i Y x hx hY
  subst hx
  obtain ⟨st, hst, hupd⟩ := update_ok N H.step i Y #[] (by simp)
  show AllFwd (N.system.update i Y #[])
  rw [hupd]
  refine step_fwd hst (H.fwd i) ?_ (by simp)
  intro k
  unfold Network.states
  by_cases hk : k < N.size
  · simp only [hk, ↓reduceDIte]; exact hY _
  · simp only [hk, ↓reduceDIte]; exact allFwd_empty

theorem ready_update (H : Hyp N P e0 C0 R0 D dA) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Ready N.routers[i] (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N H.step i Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

/-- What holds of every update of router `i` after `T'` holds eventually forever. -/
theorem eventually_of_updates (ψ : Schedule N.size) (env : N.system.Env) (X : Fin N.size → RouterState)
    (i : Fin N.size) (hlive : ψ.Live i) (Q : RouterState → Prop) (T' : Nat)
    (hQ : ∀ t, T' ≤ t + 1 → ψ.active (t + 1) i = true → Q (N.system.run ψ env X (t + 1) i)) :
    ∃ T, ∀ t, T ≤ t → Q (N.system.run ψ env X t i) := by
  obtain ⟨t0, ht0, hact⟩ := hlive T'
  suffices h : ∀ n, Q (N.system.run ψ env X (t0 + n) i) by
    refine ⟨t0, fun t ht => ?_⟩
    have := h (t - t0)
    rwa [show t0 + (t - t0) = t by omega] at this
  intro n
  induction n with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t0 = s + 1 := ⟨t0 - 1, by omega⟩
    exact hQ s (by omega) hact
  | succ n ih =>
    rw [show t0 + (n + 1) = (t0 + n) + 1 by omega]
    by_cases ha : ψ.active (t0 + n + 1) i = true
    · exact hQ _ (by omega) ha
    · rw [run_succN]; simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem ready_run (H : Hyp N P e0 C0 R0 D dA) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, env t i = #[]) (i : Fin N.size) (hlive : ψ.Live i) :
    ∃ T, ∀ t, T ≤ t → Ready N.routers[i] (N.system.run ψ env N.init t i) := by
  refine eventually_of_updates ψ env N.init i hlive _ 0 fun t _ ha => ?_
  rw [run_succN]
  simp only [ha, ↓reduceIte, henv]
  exact ready_update H i _

/-- Routers that receive a short route from `e0` along working links. -/
inductive Reach (N : Network) (e0 : Nat) (D : Nat → Nat) (F : List (Fin N.size × Fin N.size)) :
    Fin N.size → Prop
  | base (i : Fin N.size) : i.val = e0 → Reach N e0 D F i
  | step (a b : Fin N.size) : Reach N e0 D F a → (a, b) ∉ F → b.val ≠ e0 →
      (∃ l ∈ N.routers[b].bgpLinks, l.sender = a.val) → D b = D a + 1 → Reach N e0 D F b

theorem live_of_reach (H : Hyp N P e0 C0 R0 D dA) (H2 : Hyp2 N P e0 C0 R0 D dA)
    (F : List (Fin N.size × Fin N.size)) (hself : ∀ i, (i, i) ∉ F)
    (ψ : Schedule N.size) (hψ : ψ.FairExcept F) (env : N.system.Env)
    (henv : ∀ t i, env t i = #[]) (i : Fin N.size) (hr : Reach N e0 D F i) :
    ∃ T, ∀ t, T ≤ t → Live P (D i) (N.system.run ψ env N.init t i) := by
  induction hr with
  | base i he =>
    obtain ⟨Tr, hTr⟩ := ready_run H ψ env henv i (hψ.1 i)
    obtain ⟨T1, hT1⟩ := hψ.2 i i (hself i) Tr
    refine eventually_of_updates ψ env N.init i (hψ.1 i) _ T1 fun t ht ha => ?_
    rw [run_succN]
    simp only [ha, ↓reduceIte, henv]
    exact live_e0 H H2 i he _ (fun k => inv_run H ψ env henv _ k)
      (hTr _ (hT1 _ ht))
  | step a b _ hF hne hlink hD ih =>
    obtain ⟨Ta, hTa⟩ := ih
    obtain ⟨l, hl, hsend⟩ := hlink
    obtain ⟨Tr, hTr⟩ := ready_run H ψ env henv b (hψ.1 b)
    obtain ⟨T1, hT1⟩ := hψ.2 b b (hself b) Tr
    obtain ⟨T2, hT2⟩ := hψ.2 a b hF Ta
    refine eventually_of_updates ψ env N.init b (hψ.1 b) _ (max T1 T2) fun t ht ha => ?_
    rw [run_succN]
    simp only [ha, ↓reduceIte, henv]
    have hk : l.sender < N.size := hsend ▸ a.isLt
    have ha' : (⟨l.sender, hk⟩ : Fin N.size) = a := Fin.ext hsend
    refine live_step H H2 b hne _ (fun k => inv_run H ψ env henv _ k)
      (hTr _ (hT1 _ (by omega))) (fwd_run H ψ env henv _ b) hl hk (by rw [hsend]; exact hD) ?_
    rw [ha', hsend]
    exact hTa _ (hT2 _ (by omega))

end

end FatTreeTrial
