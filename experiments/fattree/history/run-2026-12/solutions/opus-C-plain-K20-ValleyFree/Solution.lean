import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VF

/-!
# V. Edge routers reach the destination along valley-free paths (20 pods, policy `plain`)

The proof is a CB-graph (`Graph.lean`, `SystemCBGraph.eventuallyStable`):

* the invariant (`Inv.lean`) keeps every router's routes for `dst` within the interface of its
  role (`Iface`, through `KeepsBlockP`): a predicate on the route's attributes, with the regex
  of the shortest paths' renderings; the links' conditions are proved by the SMT solver
  (`link_classes`, `Vcs.lean`);
* the converged predicates (`Edge.lean`, `Roots.lean`) say that a router selects a route for
  `dst` and that every route it selects has the length of a shortest path;
* at an edge router, a route of the interface with the shortest length matches the shortest
  paths' regex, and is valley-free (`VF.lean`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

namespace Sol

open LeanBatfish.Theory LeanBatfish.Smt

theorem edge_roles_net (i : Fin n) (hi : FatTree.IsEdge net i) :
    roleOf i.val = .e00 ∨ roleOf i.val = .e0 ∨ roleOf i.val = .eP := by
  have h := edge_roles
  rw [← net_eq] at h
  have := List.all_eq_true.mp h i (List.mem_finRange i)
  unfold FatTree.IsEdge at hi
  simp only [hi, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem requirement (Y : Fin n → RouterState) (hY : ∀ v, Inv v (Y v)) (hQ : ∀ v, Qsel v (Y v)) :
    EdgeValleyFree.Requirement net Y := by
  have h0 : FatTree.tierOfAs net 4200000200 = some 0 := by rw [net_eq]; exact tier_origin
  have h1 : ∀ k < 10, FatTree.tierOfAs net (4200000100 + k) = some 1 := by
    rw [net_eq]; exact tier_a0
  have h2 : ∀ c < 100, FatTree.tierOfAs net (4200100000 + c) = some 2 := by
    rw [net_eq]; exact tier_core
  have h3 : ∀ p < 20, ∀ k < 10, FatTree.tierOfAs net (4200000100 + 1000 * p + k) = some 1 := by
    rw [net_eq]; exact tier_aP
  refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
  · obtain ⟨r, hr, hrn, _⟩ := (hQ i).1
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hrb, hrn⟩ := hr
    have hS := (hQ i).2.1 r hrb hrn
    have hI : Iface (roleOf i.val) r :=
      (Every.ofKeepsP (hY i).1).2.2.1 r hrb (inBlock_iff.mpr hrn)
    have hIs : FatTree.tier (FatTree.hostOf net i) = some 0 := hi
    rcases edge_roles_net i hi with h | h | h
    · rw [h] at hI
      exact vf_e00 net i hIs r (iface_e00_path hI)
    · rw [h] at hI hS
      exact vf_e0 net i hIs h0 h1 r hS (hI.2.2.2.2.2.2.2.2.2 hS)
    · rw [h] at hI hS
      exact vf_eP net i hIs h0 h1 h2 h3 r hS (hI.2.2.2.2.2.2.2.2.2 hS)

theorem valley_free_net :
    net.system.EventuallyStable (FatTree.Quiet net) net.init (EdgeValleyFree.Requirement net) := by
  refine G.eventuallyStable (X := net.init) (fun v => inv_empty v)
    ((List.finRange n).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact connected_all v
  · intro Y hY hQ
    exact requirement Y hY fun v => hQ (v, true) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

end Sol

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  rw [← Sol.net_eq]
  exact Sol.valley_free_net

end FatTree.Plain.K20
