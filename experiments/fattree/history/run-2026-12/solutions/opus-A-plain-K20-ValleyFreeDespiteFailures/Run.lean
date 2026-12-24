import experiments.fattree.runs.trial.Live

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option linter.unusedSimpArgs false

abbrev S := N.system

theorem run_active_gen {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) {X : S.States} {t : Nat}
    {i : Fin n} (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive_gen {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) {X : S.States}
    {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

theorem states_lt' (Y : S.States) {k : Nat} (hk : k < N.size) : N.states Y k = Y ⟨k, hk⟩ :=
  states_lt_gen N Y hk

theorem states_ge' (Y : S.States) {k : Nat} (hk : ¬ k < N.size) : N.states Y k = {} :=
  states_ge_gen N Y hk

section
variable (ψ : Schedule N.size) (env : S.Env)

theorem run_active {X : Fin N.size → RouterState} {t : Nat} {i : Fin N.size} (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) :=
  run_active_gen S ψ env h

theorem run_inactive {X : Fin N.size → RouterState} {t : Nat} {i : Fin N.size} (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i :=
  run_inactive_gen S ψ env h

/-- A property that every update after `T0` establishes holds from some time on. -/
theorem ev_of_updates {X : Fin N.size → RouterState} (j : Fin N.size) (hlive : ψ.Live j)
    (P : RouterState → Prop) (T0 : Nat)
    (h : ∀ s, T0 ≤ s → ψ.active (s + 1) j = true → P (S.run ψ env X (s + 1) j)) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t j) := by
  obtain ⟨t1, hlt, hact⟩ := hlive T0
  have key : ∀ d, P (S.run ψ env X (t1 + d) j) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
      exact h s (by omega) hact
    | succ d ih =>
      rw [← Nat.add_assoc]
      cases ha : ψ.active (t1 + d + 1) j with
      | true => exact h (t1 + d) (by omega) ha
      | false => rw [run_inactive ψ env ha]; exact ih
  refine ⟨t1, fun t ht => ?_⟩
  have := key (t - t1)
  rwa [Nat.add_sub_cancel' ht] at this

/-- What a router reads of a fresh neighbor eventually satisfies what the neighbor eventually
does. -/
theorem fresh_reads {X : Fin N.size → RouterState} {j k : Fin N.size} (hf : ψ.Fresh j k) {P : RouterState → Prop}
    (hk : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t k)) :
    ∃ T, ∀ s, T ≤ s → P (S.run ψ env X (ψ.dataTime s j k) k) := by
  obtain ⟨T, hT⟩ := hk
  obtain ⟨T', hT'⟩ := hf T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

theorem update_step (j : Fin N.size) (Y : S.States) :
    ∃ st, (rtr j.val).step N.routers (N.states Y) #[] = .ok st ∧ S.update j Y #[] = st := by
  obtain ⟨st, hst, heq⟩ := update_ok N stepCheck_ok j Y #[] (by simp)
  rw [routers_fin_gen N j, ← rtr_def] at hst
  exact ⟨st, hst, heq⟩

theorem inv_run (henv : ∀ t i, env t i = #[]) :
    ∀ t (k : Fin N.size), Inv k.val (S.run ψ env N.init t k) := by
  apply System.run_invariant_adm S (Quiet N) (fun k x => Inv k.val x)
  · intro i; exact inv_empty _
  · intro i Y x hx hY
    have : x = #[] := hx
    subst this
    exact inv_update i Y hY
  · intro t i; exact henv t i

theorem inv_states (Y : S.States)
    (hY : ∀ k : Fin N.size, Inv k.val (Y k)) : ∀ k, Inv k (N.states Y k) := by
  intro k
  by_cases hk : k < N.size
  · rw [states_lt' Y hk]; exact hY ⟨k, hk⟩
  · rw [states_ge' Y hk]; exact inv_empty k

theorem ev_ready (henv : ∀ t i, env t i = #[]) (j : Fin N.size) (hlive : ψ.Live j) :
    ∃ T, ∀ t, T ≤ t → Ready j.val (S.run ψ env N.init t j) := by
  apply ev_of_updates ψ env j hlive _ 0
  intro s _ hact
  rw [run_active ψ env hact, henv]
  obtain ⟨st, hst, heq⟩ := update_step j _
  rw [heq]
  have hj : j.val < 500 := size_N ▸ j.isLt
  exact ready_step hj (inv_states _ fun k => inv_run ψ env henv _ k) hst

theorem ev_tight_e00 (henv : ∀ t i, env t i = #[]) (j : Fin N.size) (hj : j.val = e00)
    (hlive : ψ.Live j) (hfj : ψ.Fresh j j) :
    ∃ T, ∀ t, T ≤ t → Tight j.val (S.run ψ env N.init t j) := by
  obtain ⟨T1, hT1⟩ := fresh_reads ψ env hfj (ev_ready ψ env henv j hlive)
  apply ev_of_updates ψ env j hlive _ T1
  intro s hs hact
  rw [run_active ψ env hact, henv]
  obtain ⟨st, hst, heq⟩ := update_step j _
  rw [heq]
  rw [hj] at hst ⊢
  refine tight_e00 (inv_states _ fun k => inv_run ψ env henv _ k) ?_ hst
  have := hT1 (s + 1) (by omega)
  rw [states_lt' _ (show e00 < N.size by rw [size_N]; exact e00_lt)]
  have hje : j = ⟨e00, by rw [size_N]; exact e00_lt⟩ := Fin.ext hj
  subst hje
  exact this

theorem ev_tight_step (henv : ∀ t i, env t i = #[]) (j : Fin N.size) (hjne : j.val ≠ e00)
    (hlive : ψ.Live j) (hfj : ψ.Fresh j j) {l : BgpLink} (hl : l ∈ (rtr j.val).bgpLinks)
    (hks : l.sender < N.size) (hd : dist j.val = dist l.sender + 1)
    (hfk : ψ.Fresh j ⟨l.sender, hks⟩)
    (hk : ∃ T, ∀ t, T ≤ t → Tight l.sender (S.run ψ env N.init t ⟨l.sender, hks⟩)) :
    ∃ T, ∀ t, T ≤ t → Tight j.val (S.run ψ env N.init t j) := by
  obtain ⟨T1, hT1⟩ := fresh_reads ψ env hfj (ev_ready ψ env henv j hlive)
  obtain ⟨T2, hT2⟩ := fresh_reads ψ env hfk hk
  apply ev_of_updates ψ env j hlive _ (max T1 T2)
  intro s hs hact
  rw [run_active ψ env hact, henv]
  obtain ⟨st, hst, heq⟩ := update_step j _
  rw [heq]
  have hj : j.val < 500 := size_N ▸ j.isLt
  refine tight_step hj hjne (inv_states _ fun k => inv_run ψ env henv _ k) hl hd
    ?_ ?_ hst
  · rw [states_lt' _ hks]; exact hT2 (s + 1) (by omega)
  · rw [states_lt' _ j.isLt]; exact hT1 (s + 1) (by omega)

end

end FatTree.Plain.K20.Proof
