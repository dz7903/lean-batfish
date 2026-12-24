import experiments.fattree.runs.trial.Live

/-! Runs: the invariant at all times, and shortest paths eventually forever. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- A router that updates infinitely often, and whose state after each update from some time
on satisfies `Q`, eventually always satisfies `Q`. -/
theorem ev_always {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States)
    (i : Fin n) (Q : S.State → Prop) (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (T' : Nat) (hq : ∀ s, T' ≤ s → ψ.active (s + 1) i = true → Q (S.run ψ env X0 (s + 1) i)) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X0 t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T'
  have key : ∀ k, Q (S.run ψ env X0 (t' + k) i) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
      exact hq s (by omega) hact
    | succ k ih =>
    rw [show t' + (k + 1) = t' + k + 1 by omega]
    have hle : t' ≤ t' + k := by omega
    generalize t' + k = t at ih hle ⊢
    by_cases ha : ψ.active (t + 1) i = true
    · exact hq t (by omega) ha
    · have : S.run ψ env X0 (t + 1) i = S.run ψ env X0 t i := by
        rw [System.run]; simp [ha]
      rw [this]; exact ih
  refine ⟨t', fun t ht => ?_⟩
  have := key (t - t')
  rwa [show t' + (t - t') = t by omega] at this

theorem le_foldr_max {n : Nat} (f : Fin n → Nat) :
    ∀ (l : List (Fin n)) (i : Fin n), i ∈ l → f i ≤ l.foldr (fun j acc => max (f j) acc) 0 := by
  intro l
  induction l with
  | nil => intro i hi; cases hi
  | cons j rest ih =>
    intro i hi
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih i hi) (Nat.le_max_right _ _)

theorem ev_all {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ i t, T ≤ t → Q i t := by
  let f := fun i => Classical.choose (h i)
  refine ⟨(List.finRange n).foldr (fun j acc => max (f j) acc) 0, fun i t ht => ?_⟩
  exact Classical.choose_spec (h i) t
    (Nat.le_trans (le_foldr_max f _ i (List.mem_finRange i)) ht)

variable {N : Network} {d : Array Nat} {u : Array (List Nat)}

theorem run_succ_active {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States)
    (s : Nat) (i : Fin n) (hact : ψ.active (s + 1) i = true) :
    S.run ψ env X0 (s + 1) i =
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  rw [System.run]; simp [hact]

theorem inv_all (h : allB N d u = true) (hstep : N.stepCheck = true) (ψ : Schedule N.size)
    (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t i, Inv N i (N.system.run ψ env N.init t i) := by
  refine System.run_invariant_adm N.system (Quiet N) (fun i x => Inv N i x) N.init
    (fun i => inv_empty i) ?_ ψ env henv
  intro i Y x hx hY
  simp only [Quiet] at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y #[] (by simp)
  rw [heq]
  exact step_inv h i Y hY hst

theorem step_at (hstep : N.stepCheck = true) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) (s : Nat) (i : Fin N.size)
    (hact : ψ.active (s + 1) i = true) :
    ∃ st, N.routers[i].step N.routers
      (N.states (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k)) #[] = .ok st ∧
      N.system.run ψ env N.init (s + 1) i = st := by
  have he : env (s + 1) i = #[] := henv (s + 1) i
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i
    (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k) #[] (by simp)
  refine ⟨st, hst, ?_⟩
  refine (run_succ_active N.system ψ env N.init s i hact).trans ?_
  rw [he]
  exact heq

theorem mainOK_ev (h : allB N d u = true) (hstep : N.stepCheck = true) (ψ : Schedule N.size)
    (hψ : ψ.Fair) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → MainOK N i (N.system.run ψ env N.init t i) := by
  refine ev_always N.system ψ env N.init i (MainOK N i) (hψ.1 i) 0 fun s _ hact => ?_
  obtain ⟨st, hst, heq⟩ := step_at hstep ψ env henv s i hact
  rw [heq]
  exact step_mainOK h i _ (fun k => inv_all h hstep ψ env henv _ k) hst

theorem best_ev (h : allB N d u = true) (hstep : N.stepCheck = true) (ψ : Schedule N.size)
    (hψ : ψ.Fair) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ m, ∃ T, ∀ i t, T ≤ t → d[i.val]! ≤ m → Best N d i (N.system.run ψ env N.init t i) := by
  have hparts := allB_parts h
  intro m
  induction m with
  | zero =>
    apply ev_all
    intro i
    by_cases hio : i.val = origin
    · obtain ⟨Tm, hTm⟩ := mainOK_ev h hstep ψ hψ env henv i
      obtain ⟨t1, ht1⟩ := hψ.2 i i Tm
      obtain ⟨T, hT⟩ := ev_always N.system ψ env N.init i (Best N d i) (hψ.1 i) t1
        fun s hs hact => by
          obtain ⟨st, hst, heq⟩ := step_at hstep ψ env henv s i hact
          rw [heq]
          refine step_best_origin h i hio _ (fun k => inv_all h hstep ψ env henv _ k) ?_ hst
          exact hTm _ (ht1 (s + 1) (by omega))
      exact ⟨T, fun t ht _ => hT t ht⟩
    · refine ⟨0, fun t _ hd => ?_⟩
      obtain ⟨l, _, hl⟩ := (hparts.2.2.2.1 i.val (lt180 h i)).2.2.2.2.2 hio
      omega
  | succ m ih =>
    obtain ⟨Tm, hTm⟩ := ih
    apply ev_all
    intro i
    by_cases hdi : d[i.val]! ≤ m
    · exact ⟨Tm, fun t ht _ => hTm i t ht hdi⟩
    by_cases hdi' : d[i.val]! = m + 1
    · have hio : i.val ≠ origin := by
        intro hio; rw [hio, hparts.2.1] at hdi; omega
      obtain ⟨l, hl, hlt'⟩ := (hparts.2.2.2.1 i.val (lt180 h i)).2.2.2.2.2 hio
      have hl' : l ∈ N.routers[i].bgpLinks := by rw [← links_eq]; exact hl
      have hok := linkOk h (lt180 h i) hl
      have hlt : l.sender < N.size := by
        show l.sender < N.routers.size; rw [hparts.1]; exact hok.lt
      let j : Fin N.size := ⟨l.sender, hlt⟩
      obtain ⟨TM, hTM⟩ := mainOK_ev h hstep ψ hψ env henv i
      obtain ⟨t1, ht1⟩ := hψ.2 i i TM
      obtain ⟨t2, ht2⟩ := hψ.2 i j Tm
      obtain ⟨T, hT⟩ := ev_always N.system ψ env N.init i (Best N d i) (hψ.1 i) (max t1 t2)
        fun s hs hact => by
          obtain ⟨st, hst, heq⟩ := step_at hstep ψ env henv s i hact
          rw [heq]
          refine step_best h i hio _ (fun k => inv_all h hstep ψ env henv _ k) ?_ hl' hlt hlt'
            ?_ hst
          · exact hTM _ (ht1 (s + 1) (by omega))
          · exact hTm j _ (ht2 (s + 1) (by omega)) (by show d[l.sender]! ≤ m; omega)
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun t _ hd => by omega⟩

theorem upThenDown_of {l : List Nat} (h : [[0], [0, 1, 0], [0, 1, 2, 1, 0]].contains l = true) :
    UpThenDown l := by
  simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨[0], [], rfl, by decide, by decide⟩
  · exact ⟨[0, 1], [0], rfl, by decide, by decide⟩
  · exact ⟨[0, 1, 2], [1, 0], rfl, by decide, by decide⟩

/-- **The property, for any network that passes the checks.** -/
theorem valley_free_of_checks (h : allB N d u = true) (hstep : N.stepCheck = true) :
    N.system.EventuallyStable (Quiet N) N.init (EdgeValleyFree.Requirement N) := by
  intro ψ hψ env henv
  have hparts := allB_parts h
  obtain ⟨T, hT⟩ := best_ev h hstep ψ hψ env henv 4
  have hd4 : ∀ i : Fin N.size, d[i.val]! ≤ 4 := fun i =>
    (hparts.2.2.2.1 i.val (lt180 h i)).2.2.2.2.1
  refine ⟨T, fun t ht => ⟨fun i => ?_, fun i hedge r hsel => ?_⟩⟩
  · obtain ⟨y, hy, hyd⟩ := (hT i t ht (hd4 i)).1
    exact ⟨y, hy, hyd⟩
  · obtain ⟨hr, hrd⟩ := hsel
    have hb := (hT i t ht (hd4 i)).2 r hr hrd
    obtain ⟨a, ha, hg, _⟩ := (inv_all h hstep ψ env henv t i).1 r hr hrd
    have hlen : a.asPath.toList.length = d[i.val]! := by
      rw [Array.length_toList, ← asPath_eq ha]; exact hb
    obtain ⟨hmap, _⟩ := G_tight h _ i.val (lt180 h i) hg hlen
    have hpt : pathTiers N i r = (do
        let ts ← a.asPath.toList.reverse.mapM (tierF N)
        let t ← tier (hostOf N i)
        pure (ts ++ [t])) := by
      unfold pathTiers; rw [asPath_eq ha]; rfl
    have hedge' : tier (hostOf N i) = some 0 := hedge
    refine ⟨u[i.val]! ++ [0], ?_, upThenDown_of (hparts.2.2.2.2.2.2 i hedge')⟩
    rw [hpt, hmap, hedge']
    rfl

end FatTree.Plain.K12.Trial
