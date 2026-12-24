import experiments.fattree.runs.trial.Live

/-!
# Assembly: every router eventually always selects a route for the destination
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {U : Nat → Array Route} {root : Nat} {par lvl : Nat → Nat}

theorem reach_generic (hG : Good N U root par lvl) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hinv : ∀ t (i : Fin N.size), Inv U i (N.system.run ψ env N.init t i) :=
    System.run_invariant_adm N.system (Quiet N) (fun i y => Inv U i.val y) N.init
      (fun i => inv_init i.val) (fun i Y x hx hY => by
        have hx : x = #[] := hx
        subst hx
        exact inv_step hG i Y hY) ψ env henv
  have hconn : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t → Conn N root i (N.system.run ψ env N.init t i) :=
    fun i => evf_step N.system ψ hψ env N.init i (fun k y => Inv U k.val y) (Conn N root i)
      (fun k => ⟨0, fun t _ => hinv t k⟩)
      (fun Y t hY => by rw [henv' t i]; exact conn_step hG i Y hY)
  have hhas : ∀ m, ∀ i : Fin N.size, lvl i.val < m →
      ∃ T, ∀ t, T ≤ t → Has root i (N.system.run ψ env N.init t i) := by
    intro m
    induction m with
    | zero => intro i h; omega
    | succ m ih =>
      intro i hm
      by_cases hi : i.val = root
      · refine evf_step N.system ψ hψ env N.init i
          (fun k y => Inv U k.val y ∧ (k = i → Conn N root i y)) (Has root i) (fun k => ?_)
          (fun Y t hY => ?_)
        · obtain ⟨T, hT⟩ := hconn i
          refine ⟨T, fun t ht => ⟨hinv t k, fun h => ?_⟩⟩
          subst h; exact hT t ht
        · obtain ⟨st, hst, heq⟩ := update_eq hG.step i Y
          rw [henv' t i, heq]
          exact has_of_step_root hG hi hst (fun k => (hY k).1) ((hY i).2 rfl)
      · obtain ⟨hlvl, hlt, -⟩ := tree_facts hG.tree i hi
        let kk : Fin N.size := ⟨par i, hlt⟩
        have hpar := ih kk (by show lvl (par i) < m; omega)
        refine evf_step N.system ψ hψ env N.init i
          (fun k y => Inv U k.val y ∧ (k = i → Conn N root i y) ∧
            (k = kk → Has root (par i) y)) (Has root i) (fun k => ?_)
          (fun Y t hY => ?_)
        · obtain ⟨T1, hT1⟩ := hconn i
          obtain ⟨T2, hT2⟩ := hpar
          refine ⟨max T1 T2, fun t ht => ⟨hinv t k, fun h => ?_, fun h => ?_⟩⟩
          · subst h; exact hT1 t (by omega)
          · subst h; exact hT2 t (by omega)
        · obtain ⟨st, hst, heq⟩ := update_eq hG.step i Y
          rw [henv' t i, heq]
          exact has_of_step_child hG hi hlt hst (fun k => (hY k).1) ((hY kk).2.2 rfl)
            ((hY i).2.1 rfl)
  have hall : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t → Has root i (N.system.run ψ env N.init t i) :=
    fun i => hhas (lvl i.val + 1) i (Nat.lt_succ_self _)
  have hT : ∃ T : Fin N.size → Nat, ∀ i t, T i ≤ t → Has root i (N.system.run ψ env N.init t i) :=
    ⟨fun i => Classical.choose (hall i), fun i => Classical.choose_spec (hall i)⟩
  obtain ⟨T, hT⟩ := hT
  obtain ⟨M, hM⟩ := bound_fin T
  refine ⟨M, fun t ht i => ?_⟩
  obtain ⟨r, hr, hrn, -⟩ := hT i t (Nat.le_trans (hM i) ht)
  exact ⟨r, hr, hrn⟩

end FatTree.Guarded.K12.Proof
