import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Final

/-!
# VF for the fat tree with 4 pods, policy `plain`, by a converges-before graph

The CB-graph `Sol.graph` (`Graph.lean`), with symbolic interfaces (`Defs.lean`) whose link
conditions the SMT solver proves (`VcInv.lean`, `VcCarry.lean`, `VcOrigin.lean`), and whose
CB-root and CB-edge conditions are `Conv.lean`. Each edge router's predicate `Conv` ends two
link-disjoint chains (`eventuallyStable_chains` with `k = 1`), so one failed link leaves it
connected; `Final.lean` turns the predicates into the requirement.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

namespace Sol

open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The edge routers' `Conv`. -/
def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter fun i => 12 ≤ i.val).map (·, true)

/-- Two link-disjoint chains to each target, found by search and checked by `chainsOk`. -/
def cert (f : Fin network.size × Bool) : List Chain := findChains roots edges 2 f.1 f.2

theorem certs_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) :
    EdgeValleyFreeDespiteFailures.Requirement network Y := by
  intro i hi
  have hi12 := edge_idx i hi
  have hc : Conv i (Y i) := hQ (i, true) (by simp [targets, hi12])
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, r, hr, hrn, -⟩ := hc
    exact ⟨r, hr, hrn⟩
  · intro r ⟨hr, hrn⟩
    exact valley i hi12 r ((Every.ofKeepsP (hY i)).2.2.1 r hr (inBlock_of hrn))
      (hc.2.1 r hr (inBlock_of hrn))

theorem failures_ok (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) :
    ∀ x ∈ bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hs⟩ := hF _ hij
  have hne : j ≠ i := by
    intro h
    have := (link_checks i l hl).2.1
    rw [hs, h] at this
    exact this rfl
  rcases hx with rfl | rfl
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩

end Sol

open Sol in
theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) :=
  graph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty) targets 1 cert
    certs_ok _ requirement (bothWays network F) F hk (failures_ok F hF)

end FatTree.Plain.K4
