import LeanBatfish

/-! Generic facts about runs: properties that hold eventually forever propagate over links
that work. -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- `P` holds of router `i` from some time on. -/
def EF (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop) : Prop :=
  ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- Fresh reads of finitely many routers eventually all come after `T`. -/
theorem fresh_all (ψ : Schedule n) (i : Fin n) (L : List (Fin n)) (hL : ∀ k ∈ L, ψ.Fresh i k)
    (T : Nat) : ∃ t', ∀ s, t' ≤ s → ∀ k ∈ L, T ≤ ψ.dataTime s i k := by
  induction L with
  | nil => exact ⟨0, fun _ _ k hk => by cases hk⟩
  | cons a as ih =>
    obtain ⟨t1, h1⟩ := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk))
    obtain ⟨t2, h2⟩ := hL a (List.mem_cons_self) T
    refine ⟨max t1 t2, fun s hs k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h2 s (by omega)
    · exact h1 s (by omega) k hk

/-- **Propagation.** If router `i` updates infinitely often, its reads of the routers `L` are
fresh, each `k ∈ L` satisfies `P k` eventually forever, every router satisfies `I` at every
time, and an update of `i` on states where these hold (and with admissible input) gives `Q`,
then `Q` holds of `i` eventually forever. -/
theorem ef_step (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (hlive : ψ.Live i) (L : List (Fin n)) (hL : ∀ k ∈ L, ψ.Fresh i k)
    (P : Fin n → S.State → Prop) (hP : ∀ k ∈ L, EF S ψ env X k (P k))
    (I : Fin n → S.State → Prop) (hI : ∀ t k, I k (S.run ψ env X t k))
    (Adm : S.Input → Prop) (henv : ∀ t, Adm (env t i))
    (Q : S.State → Prop)
    (hupd : ∀ Y x, Adm x → (∀ k ∈ L, P k (Y k)) → (∀ k, I k (Y k)) → Q (S.update i Y x)) :
    EF S ψ env X i Q := by
  have hT : ∃ T, ∀ k ∈ L, ∀ t, T ≤ t → P k (S.run ψ env X t k) := by
    clear hL hupd
    induction L with
    | nil => exact ⟨0, fun k hk => by cases hk⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih (fun k hk => hP k (List.mem_cons_of_mem _ hk))
      obtain ⟨T2, h2⟩ := hP a List.mem_cons_self
      refine ⟨max T1 T2, fun k hk t ht => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h2 t (by omega)
      · exact h1 k hk t (by omega)
  obtain ⟨T, hT⟩ := hT
  obtain ⟨t', ht'⟩ := fresh_all ψ i L hL T
  obtain ⟨t1, ht1, hact⟩ := hlive t'
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    split
    · exact hupd _ _ (henv _) (fun k hk => hT k hk _ (ht' _ (by omega) k hk)) (fun k => hI _ k)
    · rename_i hna
      rcases Nat.lt_or_ge t t1 with h | h
      · have : t + 1 = t1 := by omega
        rw [this] at hna; exact absurd hact hna
      · exact ih h

theorem EF.mono {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n} {P Q : S.State → Prop}
    (h : EF S ψ env X i P) (hPQ : ∀ x, P x → Q x) : EF S ψ env X i Q := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, fun t ht => hPQ _ (hT t ht)⟩

theorem EF.and {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n} {P Q : S.State → Prop}
    (h1 : EF S ψ env X i P) (h2 : EF S ψ env X i Q) : EF S ψ env X i (fun x => P x ∧ Q x) := by
  obtain ⟨T1, h1⟩ := h1
  obtain ⟨T2, h2⟩ := h2
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

end FatTree.Trial
