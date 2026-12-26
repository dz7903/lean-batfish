import experiments.fattree.runs.trial.Live

/-! # Runs: what holds from some time on -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- If every update of router `i` after time `T` gives a state satisfying `Q`, and `i` updates
infinitely often, then `Q` holds of `i` from some time on. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (hlive : ψ.Live i) (T : Nat)
    (hupd : ∀ s, T ≤ s → ψ.active (s + 1) i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    by_cases hc : ψ.active (t + 1) i = true
    · rw [if_pos hc]; exact hupd t (by omega) hc
    · rw [if_neg hc]
      apply ih
      rcases Nat.lt_or_ge t t1 with h | h
      · exfalso
        have : t + 1 = t1 := by omega
        subst this
        exact hc hact
      · exact h


/-! ## Pigeonhole -/

theorem length_le_one_of_eq {α : Type} : ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hnd, h => by
    exfalso
    have hab := h a (by simp) b (by simp)
    subst hab
    simp at hnd

open Classical in
/-- If each failure kills at most one of distinct witnesses, fewer failures than witnesses leave
one alive. -/
theorem pigeon {α β : Type} (kills : β → α → Prop) :
    ∀ (fails : List β) (ws : List α), ws.Nodup →
      (∀ f, ∀ w1 ∈ ws, ∀ w2 ∈ ws, kills f w1 → kills f w2 → w1 = w2) →
      fails.length < ws.length → ∃ w ∈ ws, ∀ f ∈ fails, ¬ kills f w := by
  intro fails
  induction fails with
  | nil =>
    intro ws _ _ hl
    cases ws with
    | nil => simp at hl
    | cons w _ => exact ⟨w, by simp, by simp⟩
  | cons f fs ih =>
    intro ws hnd huniq hl
    have hk : (ws.filter (fun w => decide (kills f w))).length ≤ 1 := by
      apply length_le_one_of_eq _ (hnd.filter _)
      intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact huniq f a ha.1 b hb.1 ha.2 hb.2
    have hsum := List.length_eq_countP_add_countP (l := ws) (fun w => decide (kills f w))
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsum
    have hfe : (ws.filter (fun a => decide ¬(decide (kills f a)) = true)) = ws.filter (fun w => !decide (kills f w)) := by
      congr 1
    rw [hfe] at hsum
    obtain ⟨w, hw, hfs⟩ := ih (ws.filter (fun w => !decide (kills f w))) (hnd.filter _)
      (fun g w1 h1 w2 h2 => huniq g w1 ((List.mem_filter.mp h1).1) w2 ((List.mem_filter.mp h2).1))
      (by simp only [List.length_cons] at hl; omega)
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hw
    refine ⟨w, hw.1, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hw.2
    · exact hfs g hg

end FatTreeProof
