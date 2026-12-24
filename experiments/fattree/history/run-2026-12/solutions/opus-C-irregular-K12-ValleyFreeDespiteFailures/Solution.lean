import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.CB

/-!
# VF for the fat tree with 12 pods, policy `irregular`

The converges-before graph `G` (`CB.lean`): its invariant keeps every router's routes for the
destination in a symbolic interface (`Invariant.lean`, links by the SMT solver), every route in
an interface is valley-free (`VFRoutes.lean`), and every edge router's `sel` predicate ends six
link-disjoint chains (`Graph.lean`), so it stays connected when any 5 links fail
(`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace VF

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-- The chain certificates, checked. -/
def certCheck : Bool := targets.all fun f => chainsOk roots edges 5 f.1 f.2 (cert f)

theorem certCheck_ok : certCheck = true := by native_decide

theorem hcert : ∀ f ∈ targets, chainsOk G.roots G.edges 5 f.1 f.2 (cert f) = true := by
  intro f hf
  exact List.all_eq_true.mp certCheck_ok f hf

theorem mem_targets {i : Fin network.size} (h : FatTree.IsEdge network i) : (i, Pred.sel) ∈ targets := by
  simp only [targets, List.mem_filterMap]
  exact ⟨i, List.mem_finRange i, by simp [FatTree.IsEdge] at h; simp [h]⟩

theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, G.Inv v (Y v))
    (hQ : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) :
    ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · obtain ⟨r, hr, hn, _⟩ := hQ (i, .sel) (mem_targets hi)
    exact ⟨r, hr, hn⟩
  · have hfit := (Every.ofKeepsP (hY i)).2.2.1 r hr.1 (by simp [InBlock, block, hr.2])
    exact vf_of_iface i r hfit

theorem bothWays_ok (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) :
    ∀ x ∈ FatTree.bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  have hne : i ≠ j := by
    obtain ⟨l, hl, hs⟩ := hF (i, j) hij
    intro h
    have := ((liveCheck_spec i).1 l hl).1
    exact this (by rw [hs, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end VF

open VF in
theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  G.eventuallyStable_chains (fun _ => keepsBlockP_empty) targets 5 cert hcert
    (ValleyFreeDespiteFailures.Requirement network) requirement (bothWays network F) F hk
    (bothWays_ok F hF)

end FatTree.Irregular.K12
