import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# RF for the fat tree with 12 pods, policy `guarded`, by a converges-before graph

The CB-graph (`Trial.G`, a `SystemCBGraph`):

* invariant: each router keeps the destination's routes within the symbolic interface of its
  role (`KeepsBlockP`), and its routes are usable for forwarding; kept by every update, from
  the link conditions that the SMT solver proves (`Trial.links_ok`, `link_classes`) and the
  origination conditions of `edge0_0` (`Trial.origin_keep`, `route_vc`);
* converged predicates: the neighbors' addresses resolve (`conn`), `edge0_0` has its connected
  route (`orig`), the router has a best path to the destination that it advertises (`has`);
* roots: `conn` everywhere, `orig` and `has` at `edge0_0`; edges: `has` along each link of the
  valley-free paths from `edge0_0` (`Trial.delivers`), the delivery proved by the solver.

Every edge router ends 6 pairwise link-disjoint chains (`Trial.chainsChk`, decided), so any 5
failed links leave one (`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

namespace Trial

open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

set_option maxRecDepth 1000000

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edges he
    intro heq
    exact ((facts v).links l hl).2.1 (congrArg Fin.val heq)
  inv_empty := fun _ => ⟨keepsBlockP_empty, allFwd_empty⟩
  inv_update := by
    intro v Y x hx hY
    obtain ⟨st, _, heq, hinv⟩ := step_of v Y x hx hY
    rw [heq]
    exact hinv
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl | rfl⟩
    · exact root_conn v Y x hx hY
    · obtain rfl : v = e00 := Fin.ext hv
      exact root_orig Y x hx hY
    · obtain rfl : v = e00 := Fin.ext hv
      exact root_has Y x hx hY (hown .orig (by simp))
  edge_update := by
    intro e he Y x hx hY hprem hown
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edges he
    exact edge_has v hl hd Y x hx hY hprem (hown .conn (by simp))

end Trial

set_option maxRecDepth 1000000 in
open Trial in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  have hX : ∀ v, G.Inv v (network.init v) := fun v => G.inv_empty v
  have hroots : G.roots = roots := rfl
  have hedges : G.edges = edges := rfl
  have hcert : ∀ f ∈ targets, LeanBatfish.Theory.IndexedCBGraph.chainsOk G.roots G.edges 5 f.1 f.2 (cert f) = true := by
    rw [hroots, hedges]
    intro f hf
    have h := chainsChk_ok
    simp only [chainsChk, List.all_eq_true] at h
    exact h f hf
  have hφ : ∀ Y : network.system.States, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → ReachDespiteFailures.Requirement network Y := by
    intro Y _ hQ i hi
    have hmem : (i, Idx.has) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨b, hb, hbn, -⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  have hF' : ∀ x ∈ bothWays network F, x.1 ≠ x.2 ∧
      ∃ y ∈ F, LeanBatfish.Theory.IndexedCBGraph.sameLink x y = true := by
    intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      obtain ⟨l, hl, hs⟩ := hF _ hij
      intro h
      subst h
      exact ((facts i).links l hl).2.1 hs
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩
  exact G.eventuallyStable_chains hX targets 5 cert hcert _ hφ (bothWays network F) F hk hF'

end FatTree.Guarded.K12
