import experiments.fattree.runs.trial.Live

/-! Runs: the invariant at all times, and the shortest routes, layer by layer. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Theory
attribute [local irreducible] FatTree.Plain.K20.network

theorem run_succ (ψ : Schedule network.size) (env : network.system.Env) (X : network.system.States)
    (t : Nat) (i : Fin network.size) :
    network.system.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        network.system.update i (fun k => network.system.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else network.system.run ψ env X t i := by
  rw [System.run]

theorem eventually_of_updates (ψ : Schedule network.size) (env : network.system.Env)
    (X : network.system.States) (i : Fin network.size)
    (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true) (P : RouterState → Prop) (T : Nat)
    (hstep : ∀ s, T ≤ s → ψ.active (s + 1) i = true → P (network.system.run ψ env X (s + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → P (network.system.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = t' + m := ⟨t - t', by omega⟩
  clear ht
  induction m with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [Nat.add_zero, hs]; rw [hs] at hact
    exact hstep s (by omega) hact
  | succ m ih =>
    rw [← Nat.add_assoc]
    by_cases ha : ψ.active (t' + m + 1) i = true
    · exact hstep _ (by omega) ha
    · rw [run_succ, if_neg ha]; exact ih

theorem update_mainOk (i : Fin network.size) (Y : Fin network.size → RouterState) :
    MainOk i.val (network.system.update i Y #[]) := by
  have hi : i.val < 500 := size_eq ▸ i.isLt
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [hupd]
  exact step_mainOk hi (by rw [← rt_eq]; exact hst)

section
variable (ψ : Schedule network.size) (hf : ψ.Fair) (env : network.system.Env)
  (henv : ∀ t i, FatTree.Quiet network i (env t i))


include henv in
theorem inv_always : ∀ t (k : Fin network.size), Inv k.val (network.system.run ψ env network.init t k) :=
  System.run_invariant_adm network.system (FatTree.Quiet network) (fun k x => Inv k.val x) network.init
    (fun k y hy => by simp [Network.init] at hy)
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact update_inv i Y hY) ψ env henv

include hf henv in
theorem mainOk_eventually (i : Fin network.size) : ∃ T, ∀ t, T ≤ t → MainOk i.val (network.system.run ψ env network.init t i) := by
  refine eventually_of_updates ψ env network.init i (hf.1 i) _ 0 fun s _ hact => ?_
  rw [run_succ ψ env network.init, if_pos hact, show env (s + 1) i = #[] from henv _ _]
  exact update_mainOk i _

include hf henv in
theorem best_layer : ∀ d (i : Fin network.size), D i.val = d →
    ∃ T, ∀ t, T ≤ t → BestArr i.val (network.system.run ψ env network.init t i).bgpBest := by
  intro d
  induction d with
  | zero =>
    intro i hd
    have hi : i.val < 500 := size_eq ▸ i.isLt
    have he : i.val = e0 := ((routerFacts hi).d0).1 hd
    obtain ⟨TM, hTM⟩ := mainOk_eventually ψ hf env henv i
    obtain ⟨t2, ht2⟩ := hf.2 i i TM
    refine eventually_of_updates ψ env network.init i (hf.1 i) (fun x => BestArr i.val x.bgpBest) t2 fun s hs hact => ?_
    rw [run_succ ψ env network.init, if_pos hact, show env (s + 1) i = #[] from henv _ _]
    exact (update_best i _ (fun k => inv_always ψ env henv _ k) (hTM _ (ht2 _ (by omega)))
      (fun hne => absurd he hne)).1
  | succ d ih =>
    intro i hd
    have hi : i.val < 500 := size_eq ▸ i.isLt
    have rf := routerFacts hi
    have hne : i.val ≠ e0 := by intro he; rw [rf.d0.2 he] at hd; cases hd
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (rf.parent hne)
    have hk' := hk
    unfold parents at hk'
    simp only [List.mem_filter, List.mem_map, beq_iff_eq] at hk'
    obtain ⟨⟨l, hl, rfl⟩, hdk⟩ := hk'
    have hl := Array.mem_toList_iff.mp hl
    have lf := linkFacts hi hl
    let kf : Fin network.size := ⟨l.sender, size_eq ▸ lf.sender⟩
    obtain ⟨Tk, hTk⟩ := ih kf (by show D l.sender = d; omega)
    obtain ⟨TM, hTM⟩ := mainOk_eventually ψ hf env henv i
    obtain ⟨t1, ht1⟩ := hf.2 i kf Tk
    obtain ⟨t2, ht2⟩ := hf.2 i i TM
    refine eventually_of_updates ψ env network.init i (hf.1 i) (fun x => BestArr i.val x.bgpBest) (max t1 t2) fun s hs hact => ?_
    rw [run_succ ψ env network.init, if_pos hact, show env (s + 1) i = #[] from henv _ _]
    refine (update_best i _ (fun k => inv_always ψ env henv _ k) (hTM _ (ht2 _ (by omega)))
      (fun _ => ⟨l, hl, hdk, ?_⟩)).1
    erw [states_fin lf.sender]
    exact hTk _ (ht1 _ (by omega))

end

end FatTree.Plain.K20.Sol
