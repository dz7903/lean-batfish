import experiments.fattree.runs.trial.Step

/-!
# Liveness: along the links that work, every router of `reach` eventually always selects a
route for the destination that it advertises
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-- The initial states, as states of the system. -/
def I0 : S.States := N.init

theorem inv_run0 (ψ : Schedule N.size) (env : S.Env) (henv : ∀ t i, Open N i (env t i)) :
    ∀ t i, Inv i (S.run ψ env I0 t i) := inv_run ψ env henv

section
variable {ψ : Schedule N.size} {env : S.Env}

theorem run_active {t : Nat} {i : Fin N.size} (h : ψ.active (t + 1) i = true) :
    S.run ψ env I0 (t + 1) i =
      S.update i (fun k => S.run ψ env I0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run.eq_2]; simp [h]

theorem run_idle {t : Nat} {i : Fin N.size} (h : ¬ ψ.active (t + 1) i = true) :
    S.run ψ env I0 (t + 1) i = S.run ψ env I0 t i := by
  rw [System.run.eq_2]; simp [h]

/-- What every update from time `a` on gives holds from time `a` on, if `i` updates at `a`. -/
theorem stays {i : Fin N.size} {P : RouterState → Prop} {a : Nat} (ha0 : 0 < a)
    (ha : ψ.active a i = true)
    (hP : ∀ t, a ≤ t + 1 → ψ.active (t + 1) i = true → P (S.run ψ env I0 (t + 1) i)) :
    ∀ t, a ≤ t → P (S.run ψ env I0 t i) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro hle
    by_cases hact : ψ.active (t + 1) i = true
    · exact hP t hle hact
    · by_cases hat : a ≤ t
      · rw [run_idle hact]; exact ih hat
      · have : a = t + 1 := by omega
        subst this
        exact absurd ha hact

/-- If, from some time on, what router `i` reads makes every update give `G`, then `G` holds
of `i` from some time on. -/
theorem eventually_of_reads {i : Fin N.size} (G : RouterState → Prop) (R : S.States → Prop)
    (hlive : ψ.Live i)
    (hR : ∃ T, ∀ s, T ≤ s → R (fun k => S.run ψ env I0 (ψ.dataTime s i k) k))
    (hone : ∀ s Y, R Y → G (S.update i Y (env s i))) :
    ∃ T, ∀ t, T ≤ t → G (S.run ψ env I0 t i) := by
  obtain ⟨T, hT⟩ := hR
  obtain ⟨a, haT, ha⟩ := hlive T
  refine ⟨a, stays (by omega) ha (fun t hat hact => ?_)⟩
  rw [run_active hact]
  exact hone _ _ (hT (t + 1) (by omega))

/-- What holds of `k` from some time on holds of what `i` reads of `k` from some time on, if
the link works. -/
theorem reads_eventually {i k : Fin N.size} {Q : RouterState → Prop} (hf : ψ.Fresh i k)
    (h : ∃ T, ∀ t, T ≤ t → Q (S.run ψ env I0 t k)) :
    ∃ T, ∀ s, T ≤ s → Q (S.run ψ env I0 (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := hf T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

variable (F : List (Fin N.size × Fin N.size)) (hψ : ψ.FairExcept F)
  (henv : ∀ t i, Open N i (env t i))
include hψ henv

theorem post_eventually (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Post i (S.run ψ env I0 t i) := by
  refine eventually_of_reads (Post i) (fun Y => ∀ k, Inv k (Y k)) (hψ.1 i)
    ⟨0, fun s _ k => inv_run0 ψ env henv _ k⟩ (fun s Y hY => ?_)
  obtain ⟨st, hst, hupd⟩ := update_step i Y (henv s i)
  rw [hupd]
  exact post_step i Y hY (henv s i) hst

theorem postRoot_eventually :
    ∃ T, ∀ t, T ≤ t → PostRoot (S.run ψ env I0 t e00F) := by
  refine eventually_of_reads PostRoot (fun _ => True) (hψ.1 e00F)
    ⟨0, fun _ _ => trivial⟩ (fun s Y _ => ?_)
  obtain ⟨st, hst, hupd⟩ := update_step e00F Y (henv s e00F)
  rw [hupd]
  exact postRoot_step Y hst

theorem root_eventually (hself : (e00F, e00F) ∉ F) :
    ∃ T, ∀ t, T ≤ t → Good e00F (S.run ψ env I0 t e00F) := by
  obtain ⟨T, hT⟩ := reads_eventually (hψ.2 e00F e00F hself) (postRoot_eventually F hψ henv)
  refine eventually_of_reads (Good e00F)
    (fun Y => (∀ k, Inv k (Y k)) ∧ PostRoot (Y e00F)) (hψ.1 e00F)
    ⟨T, fun s hs => ⟨fun k => inv_run0 ψ env henv _ k, hT s hs⟩⟩ (fun s Y hY => ?_)
  obtain ⟨st, hst, hupd⟩ := update_step e00F Y (henv s e00F)
  rw [hupd]
  exact good_root_step Y hY.1 hY.2 hst

theorem hop_eventually (i : Fin N.size) (hne : i.val ≠ e00) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hhop : hopCheck N.routers[i] l = true)
    (hlt : l.sender < N.size) (hfk : ψ.Fresh i ⟨l.sender, hlt⟩) (hfi : ψ.Fresh i i)
    (hk : ∃ T, ∀ t, T ≤ t → Good ⟨l.sender, hlt⟩ (S.run ψ env I0 t ⟨l.sender, hlt⟩)) :
    ∃ T, ∀ t, T ≤ t → Good i (S.run ψ env I0 t i) := by
  obtain ⟨T1, h1⟩ := reads_eventually hfk hk
  obtain ⟨T2, h2⟩ := reads_eventually hfi (post_eventually F hψ henv i)
  refine eventually_of_reads (Good i)
    (fun Y => (∀ k, Inv k (Y k)) ∧ Good ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩) ∧ Post i (Y i))
    (hψ.1 i)
    ⟨max T1 T2, fun s hs => ⟨fun k => inv_run0 ψ env henv _ k, h1 s (by omega), h2 s (by omega)⟩⟩
    (fun s Y hY => ?_)
  obtain ⟨st, hst, hupd⟩ := update_step i Y (henv s i)
  rw [hupd]
  exact good_step i hne hl hhop Y hY.1 (henv s i) hlt hY.2.1 hY.2.2 hst

end

theorem reach_good {ψ : Schedule N.size} {env : S.Env} (F : List (Fin N.size × Fin N.size))
    (hψ : ψ.FairExcept (bothWays N F)) (henv : ∀ t i, Open N i (env t i))
    (hself : ∀ i : Fin N.size, (i, i) ∉ bothWays N F) :
    ∀ m, ∀ i ∈ reach F m, ∃ T, ∀ t, T ≤ t → Good i (S.run ψ env I0 t i) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp only [reach, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hi
    have : i = e00F := Fin.ext hi
    subst this
    exact root_eventually _ hψ henv (hself _)
  | succ m ih =>
    intro i hi
    simp only [reach, reachStep, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      List.contains_iff_mem, Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true',
      List.any_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hne, l, hl, ⟨k, hk, hks, hkF⟩, hhop⟩
    · exact ih i hi
    · have hlt := (link_ok i hl).1
      have hkeq : k = ⟨l.sender, hlt⟩ := Fin.ext hks
      subst hkeq
      have hkF' : (⟨l.sender, hlt⟩, i) ∉ bothWays N F := by
        intro h
        have : (bothWays N F).contains (⟨l.sender, hlt⟩, i) = true := List.contains_iff_mem.mpr h
        rw [this] at hkF; cases hkF
      exact hop_eventually _ hψ henv i hne hl hhop hlt (hψ.2 _ _ hkF') (hψ.2 _ _ (hself i))
        (ih _ hk)

theorem eventually_all {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

end FatTree.Open.K4.Trial
