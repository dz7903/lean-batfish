import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V for the fat tree with 4 pods, policy `plain`

See `NOTES.md`. Router by router (`Proof.lean`): the routes for the destination stay among
computed sets (`Defs.lean`, checked in `Checks.lean`); after a first update next hops resolve;
then, by hop distance from `edge0_0`, every router selects and exports a shortest route; and
the shortest routes of the edge routers are valley-free.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  intro ψ hf env henv
  have henv' : ∀ t i, env t i = #[] := henv
  -- Always: the routes are known.
  have hinv : ∀ t (k : Fin network.size),
      Sol.Inv k.val (network.system.run ψ env network.init t k) :=
    network.system.run_invariant_adm (Quiet network) (fun k x => Sol.Inv k.val x) network.init
      (fun _ => ⟨keepsBlock_empty, trivial⟩)
      (fun i Y x hx hY => by
        have : x = #[] := hx
        subst this
        exact Sol.inv_update i Y hY) ψ env henv
  -- Eventually: every router has updated once.
  have hupd : ∃ T, ∀ t, T ≤ t → ∀ k : Fin network.size,
      Sol.Inv k.val (network.system.run ψ env network.init t k) ∧
      Sol.Upd k.val (network.system.run ψ env network.init t k) := by
    obtain ⟨T, hT⟩ := Sol.fin_max
      (fun k t => Sol.Upd k.val (network.system.run ψ env network.init t k)) (fun i =>
        Sol.ev_update network.system ψ hf env network.init i (fun k x => Sol.Inv k.val x)
          (fun x => Sol.Upd i.val x) ⟨0, fun t _ k => hinv t k⟩
          (fun Y t hY => by rw [henv']; exact Sol.upd_update i Y hY))
    exact ⟨T, fun t ht k => ⟨hinv t k, hT k t ht⟩⟩
  -- Eventually, by distance from `edge0_0`: every router has converged for the destination.
  have hgood : ∀ m, ∀ i : Fin network.size, Sol.d i.val = m →
      ∃ T, ∀ t, T ≤ t → Sol.Good i.val (network.system.run ψ env network.init t i) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro i hi
      by_cases h12 : i.val = 12
      · exact Sol.ev_update network.system ψ hf env network.init i
          (fun k x => Sol.Inv k.val x ∧ Sol.Upd k.val x) (fun x => Sol.Good i.val x) hupd
          (fun Y t hY => by
            rw [henv']
            exact Sol.good12_update i h12 Y (fun k => (hY k).1) ((hY i).2))
      · have hP : ∃ T, ∀ t, T ≤ t → ∀ k : Fin network.size,
            (Sol.Inv k.val (network.system.run ψ env network.init t k) ∧
              Sol.Upd k.val (network.system.run ψ env network.init t k)) ∧
            (Sol.isGood i.val k.val = true →
              Sol.Good k.val (network.system.run ψ env network.init t k)) := by
          obtain ⟨T1, hT1⟩ := hupd
          obtain ⟨T2, hT2⟩ := Sol.fin_max
            (fun k t => Sol.isGood i.val k.val = true →
              Sol.Good k.val (network.system.run ψ env network.init t k)) (fun k => by
                by_cases hk : Sol.isGood i.val k.val = true
                · have hlt : Sol.d k.val < m := by
                    simp only [Sol.isGood, beq_iff_eq] at hk; omega
                  obtain ⟨T, hT⟩ := ih _ hlt k rfl
                  exact ⟨T, fun t ht _ => hT t ht⟩
                · exact ⟨0, fun t _ h => absurd h hk⟩)
          exact ⟨max T1 T2, fun t ht k => ⟨hT1 t (by omega) k, hT2 k t (by omega)⟩⟩
        exact Sol.ev_update network.system ψ hf env network.init i
          (fun k x => (Sol.Inv k.val x ∧ Sol.Upd k.val x) ∧
            (Sol.isGood i.val k.val = true → Sol.Good k.val x)) (fun x => Sol.Good i.val x) hP
          (fun Y t hY => by
            rw [henv']
            exact Sol.good_update i h12 Y (fun k => (hY k).1.1) ((hY i).1.2) (fun k hk => (hY k).2 hk))
  obtain ⟨T, hT⟩ := Sol.fin_max
    (fun k t => Sol.Good k.val (network.system.run ψ env network.init t k))
    (fun k => hgood _ k rfl)
  refine ⟨T, fun t ht => ⟨fun i => ?_, fun i hedge r hr => ?_⟩⟩
  · obtain ⟨⟨r, hr, hrG, _⟩, _, _⟩ := hT i t ht
    have hrS := (Sol.basic (Sol.lt20 i)).2.2.2.2.2.2.1 r hrG
    exact ⟨r, hr, Sol.blk_iff.mp ((Sol.basic (Sol.lt20 i)).2.2.2.2.2.2.2.1 r hrS)⟩
  · obtain ⟨_, hbest, _⟩ := hT i t ht
    have hrS := hbest r hr.1 (Sol.blk_iff.mpr hr.2)
    have hvf := Sol.hVF
    simp only [Sol.chkVF, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Array.all_eq_true'] at hvf
    rcases hvf i (List.mem_finRange i) with h | h
    · exact absurd hedge h
    · exact Sol.valleyFree_of (h r hrS)

end FatTree.Plain.K4
