import LeanBatfish

/-!
# From per-router update lemmas to eventual stability

Generic facts about runs (`LeanBatfish.Theory.System.run`) under fair schedules:

* `stage`: if `P` holds of every router from some time on, and an update that reads states
  satisfying `P` gives a state satisfying `Q`, then `Q` holds of every router from some time on.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- The state of a router that does not update keeps its value. -/
theorem run_quiet (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (T : Nat) :
    ∀ d, (∀ s, T < s → s ≤ T + d → ψ.active s i = false) →
      S.run ψ env X (T + d) i = S.run ψ env X T i := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    have ha := h (T + d + 1) (by omega) (by omega)
    rw [show T + (d + 1) = (T + d) + 1 by omega, System.run]
    simp only [ha]
    exact ih fun s h1 h2 => h s h1 (by omega)

/-- At a time when a router updates, its state is its update. -/
theorem run_active (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (s : Nat)
    (h : ψ.active (s + 1) i = true) :
    S.run ψ env X (s + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  rw [System.run]; simp only [h]; rfl

/-- The state at `t` of a router that updated after `T` is the result of its last update,
at some time in `(T, t]`. -/
theorem run_last (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (T : Nat) :
    ∀ t, (∃ s, T < s ∧ s ≤ t ∧ ψ.active s i = true) →
      ∃ s, T < s + 1 ∧ s + 1 ≤ t ∧ ψ.active (s + 1) i = true ∧
        S.run ψ env X t i =
          S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  intro t
  induction t with
  | zero => intro ⟨s, h1, h2, _⟩; omega
  | succ t ih =>
    intro hex
    by_cases ha : ψ.active (t + 1) i = true
    · exact ⟨t, by obtain ⟨s, h1, h2, _⟩ := hex; omega, Nat.le_refl _, ha, run_active S ψ env X i t ha⟩
    · have hex' : ∃ s, T < s ∧ s ≤ t ∧ ψ.active s i = true := by
        obtain ⟨s, h1, h2, h3⟩ := hex
        refine ⟨s, h1, ?_, h3⟩
        rcases Nat.lt_or_ge s (t + 1) with h | h
        · omega
        · have : s = t + 1 := by omega
          subst this; exact absurd h3 ha
      obtain ⟨s, h1, h2, h3, h4⟩ := ih hex'
      refine ⟨s, h1, by omega, h3, ?_⟩
      rw [System.run]
      simp only [Bool.not_eq_true] at ha
      simp only [ha]
      exact h4

/-- Under a fair schedule, after any time there is a time by which every router updated. -/
theorem all_active (ψ : Schedule n) (hf : ψ.Fair) (T : Nat) :
    ∃ T', ∀ i, ∃ s, T < s ∧ s ≤ T' ∧ ψ.active s i = true := by
  have key : ∀ m, m ≤ n → ∃ T', ∀ i : Fin n, i.val < m → ∃ s, T < s ∧ s ≤ T' ∧ ψ.active s i = true := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨T1, h1⟩ := ih (by omega)
      obtain ⟨s, hs, ha⟩ := hf.1 ⟨m, by omega⟩ T
      refine ⟨max T1 s, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i.val m with h | h
      · obtain ⟨s', a, b, c⟩ := h1 i h
        exact ⟨s', a, Nat.le_trans b (Nat.le_max_left _ _), c⟩
      · have : i = ⟨m, by omega⟩ := Fin.ext (by simp only []; omega)
        rw [this]
        exact ⟨s, hs, Nat.le_max_right _ _, ha⟩
  obtain ⟨T', h⟩ := key n (Nat.le_refl _)
  exact ⟨T', fun i => h i i.isLt⟩

/-- Under a fair schedule, from some time on every read is of a time after `T`. -/
theorem all_fresh (ψ : Schedule n) (hf : ψ.Fair) (T : Nat) :
    ∃ T', ∀ s, T' ≤ s → ∀ i k, T ≤ ψ.dataTime s i k := by
  have key : ∀ m, m ≤ n * n → ∃ T', ∀ s, T' ≤ s → ∀ i k : Fin n, i.val * n + k.val < m →
      T ≤ ψ.dataTime s i k := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨T1, h1⟩ := ih (by omega)
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at hm
        · exact h
      have hi : m / n < n := by
        rw [Nat.div_lt_iff_lt_mul hn]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hk : m % n < n := Nat.mod_lt _ hn
      obtain ⟨T2, h2⟩ := hf.2 ⟨m / n, hi⟩ ⟨m % n, hk⟩ T
      refine ⟨max T1 T2, fun s hs i k hik => ?_⟩
      rcases Nat.lt_or_ge (i.val * n + k.val) m with h | h
      · exact h1 s (Nat.le_trans (Nat.le_max_left _ _) hs) i k h
      · have heq : i.val * n + k.val = m := by omega
        have hi' : i.val = m / n := by
          rw [← heq, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt k.isLt]; simp
        have hk' : k.val = m % n := by
          rw [← heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
        have e1 : i = ⟨m / n, hi⟩ := Fin.ext hi'
        have e2 : k = ⟨m % n, hk⟩ := Fin.ext hk'
        subst e1 e2
        exact h2 s (Nat.le_trans (Nat.le_max_right _ _) hs)
  obtain ⟨T', h⟩ := key (n * n) (Nat.le_refl _)
  refine ⟨T', fun s hs i k => h s hs i k ?_⟩
  have := i.isLt; have := k.isLt
  calc i.val * n + k.val < i.val * n + n := by omega
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)

/-- **One stage of propagation.** If `P` holds of every router from time `T` on, and every
admissible update that reads states satisfying `P` gives a state satisfying `Q`, then `Q`
holds of every router from some time on. -/
theorem stage (Adm : Fin n → S.Input → Prop) (ψ : Schedule n) (hf : ψ.Fair) (env : S.Env)
    (henv : ∀ t i, Adm i (env t i)) (X : S.States) (P Q : Fin n → S.State → Prop)
    (T : Nat) (hP : ∀ t, T ≤ t → ∀ i, P i (S.run ψ env X t i))
    (hQ : ∀ i (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → Q i (S.update i Y x)) :
    ∃ T', ∀ t, T' ≤ t → ∀ i, Q i (S.run ψ env X t i) := by
  obtain ⟨T1, h1⟩ := all_fresh ψ hf T
  obtain ⟨T2, h2⟩ := all_active ψ hf T1
  refine ⟨T2, fun t ht i => ?_⟩
  obtain ⟨s', a, b, c⟩ := h2 i
  obtain ⟨s, hs1, hs2, _, heq⟩ := run_last S ψ env X i T1 t ⟨s', a, by omega, c⟩
  rw [heq]
  exact hQ i _ _ (henv _ _) fun k => hP _ (h1 _ (by omega) i k) k

end FatTree.Paths.K4.Trial
