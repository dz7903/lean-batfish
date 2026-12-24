import experiments.fattree.runs.trial.Step

/-!
# Eventually forever

Under a fair schedule, a property that every update establishes once the routers it reads
satisfy theirs eventually holds forever. Applied along the tree `parentTab`, every router
eventually always selects a route for the destination.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

section
variable {n : Nat}

/-- Finitely many "from some time on" facts hold together from some time on. -/
theorem eventually_all {α : Type} (P : α → Nat → Prop) :
    ∀ l : List α, (∀ k ∈ l, ∃ T, ∀ s, T ≤ s → P k s) → ∃ T, ∀ s, T ≤ s → ∀ k ∈ l, P k s
  | [], _ => ⟨0, fun _ _ _ hk => by cases hk⟩
  | a :: as, h => by
    obtain ⟨T1, h1⟩ := h a List.mem_cons_self
    obtain ⟨T2, h2⟩ := eventually_all P as fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨max T1 T2, fun s hs k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h1 s (by omega)
    · exact h2 s (by omega) k hk

theorem eventually_fin (P : Fin n → Nat → Prop) (h : ∀ k, ∃ T, ∀ s, T ≤ s → P k s) :
    ∃ T, ∀ s, T ≤ s → ∀ k, P k s := by
  obtain ⟨T, hT⟩ := eventually_all P (List.finRange n) fun k _ => h k
  exact ⟨T, fun s hs k => hT s hs k (List.mem_finRange k)⟩

variable (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

/-- Router `i` satisfies `Q` from some time on. -/
def EvF (i : Fin n) (Q : S.State → Prop) : Prop := ∃ T, ∀ s, T ≤ s → Q (S.run ψ env X s i)

theorem propagate (hfair : ψ.Fair) (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i))
    (Q : Fin n → S.State → Prop) (hQ : ∀ k, EvF S ψ env X k (Q k)) (i : Fin n)
    (R : S.State → Prop)
    (hstep : ∀ (Y : S.States) x, Adm i x → (∀ k, Q k (Y k)) → R (S.update i Y x)) :
    EvF S ψ env X i R := by
  obtain ⟨T, hT⟩ := eventually_fin (fun k s => Q k (S.run ψ env X s k)) hQ
  obtain ⟨T', hT'⟩ := eventually_fin (fun k s => T ≤ ψ.dataTime s i k) (fun k => hfair.2 i k T)
  obtain ⟨t0, ht0, hact⟩ := hfair.1 i T'
  have key : ∀ m, T' ≤ m + 1 → ψ.active (m + 1) i = true → R (S.run ψ env X (m + 1) i) := by
    intro m hm ha
    rw [System.run]
    simp only [ha, ↓reduceIte]
    exact hstep _ _ (henv _ _) fun k => hT _ (hT' (m + 1) hm k) k
  have hall : ∀ j, R (S.run ψ env X (t0 + j) i) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨m, hm⟩ : ∃ m, t0 = m + 1 := ⟨t0 - 1, by omega⟩
      rw [Nat.add_zero, hm]
      exact key m (by omega) (hm ▸ hact)
    | succ j ih =>
      by_cases ha : ψ.active (t0 + j + 1) i = true
      · exact key (t0 + j) (by omega) ha
      · rw [← Nat.add_assoc, System.run]
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ih
  refine ⟨t0, fun s hs => ?_⟩
  have := hall (s - t0)
  rwa [Nat.add_sub_cancel' hs] at this

end

section
variable (ψ : Schedule N.size) (env : N.system.Env)

theorem evF_inv (henv : ∀ t i, Open N i (env t i)) (k : Fin N.size) :
    EvF N.system ψ env N.init k (Inv k) :=
  ⟨0, fun s _ => run_inv ψ env henv s k⟩

theorem evF_and {k : Fin N.size} {P Q : RouterState → Prop}
    (hP : EvF N.system ψ env N.init k P) (hQ : EvF N.system ψ env N.init k Q) :
    EvF N.system ψ env N.init k (fun x => P x ∧ Q x) := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun s hs => ⟨h1 s (by omega), h2 s (by omega)⟩⟩

theorem evF_true (k : Fin N.size) : EvF N.system ψ env N.init k (fun _ => True) :=
  ⟨0, fun _ _ => trivial⟩

theorem evF_ready (hfair : ψ.Fair) (henv : ∀ t i, Open N i (env t i)) (i : Fin N.size) :
    EvF N.system ψ env N.init i (Ready N.routers[i]) :=
  propagate N.system ψ env N.init hfair (Open N) henv (fun k => Inv k) (evF_inv ψ env henv) i _
    fun Y x hx hY => ready_update i Y x hx hY

theorem depth_lt {i : Fin N.size} (ho : i.val ≠ origin) :
    depthTab.getD (parentTab.getD i 0) 0 < depthTab.getD i 0 := by
  obtain ⟨_, _, _, _, hrest⟩ := shape_of_live (live_of i i.isLt) (getElem?_fin i)
  have hne : (i.val == origin) = false := by simpa using ho
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
  exact hrest.2

theorem evF_good (hfair : ψ.Fair) (henv : ∀ t i, Open N i (env t i)) :
    ∀ d (i : Fin N.size), depthTab.getD i 0 < d → EvF N.system ψ env N.init i (Good N.routers[i]) := by
  intro d
  induction d with
  | zero => intro i h; omega
  | succ d ih =>
    intro i hd
    let Q : Fin N.size → RouterState → Prop := fun k x =>
      Inv k x ∧ (k = i → Ready N.routers[i] x) ∧
        (i.val ≠ origin → k.val = parentTab.getD i 0 → Good N.routers[k] x)
    have hQ : ∀ k, EvF N.system ψ env N.init k (Q k) := by
      intro k
      refine evF_and ψ env (evF_inv ψ env henv k) (evF_and ψ env ?_ ?_)
      · by_cases hk : k = i
        · subst hk
          obtain ⟨T, hT⟩ := evF_ready ψ env hfair henv k
          exact ⟨T, fun s hs _ => hT s hs⟩
        · exact ⟨0, fun _ _ h => absurd h hk⟩
      · by_cases hp : i.val ≠ origin ∧ k.val = parentTab.getD i 0
        · have hlt := depth_lt hp.1
          rw [← hp.2] at hlt
          obtain ⟨T, hT⟩ := ih k (by omega)
          exact ⟨T, fun s hs _ _ => hT s hs⟩
        · exact ⟨0, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    refine propagate N.system ψ env N.init hfair (Open N) henv Q hQ i _ fun Y x hx hY => ?_
    refine good_update i Y x hx (fun k => (hY k).1) ((hY i).2.1 rfl) fun ho hk => ?_
    exact (hY ⟨_, hk⟩).2.2 ho rfl

end

end FatTree.Open.K4.Proof
