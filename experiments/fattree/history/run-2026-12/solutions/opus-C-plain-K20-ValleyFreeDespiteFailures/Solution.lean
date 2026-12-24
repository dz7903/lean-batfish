import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 20 pods, policy `plain`

The CB-graph `Sol.G` (`Graph.lean`) with its chain certificates gives the eventual stability of
`Qbest` at every edge router when any 9 links fail (`eventuallyStable_chains`). With the
invariant, `Qbest` gives the requirement: an edge router selects a route, and every route it
selects has a shortest path of the interface's shape, which is valley-free (`Parse.lean`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Sol

theorem Sol.valleyFree_nil {i : Fin network.size}
    (ht : FatTree.tier (FatTree.hostOf network i) = some 0) {r : Route} (hp : r.asPath = #[]) :
    FatTree.ValleyFree network i r := by
  refine ⟨[0], ?_, ⟨[0], [], rfl, by decide, by decide⟩⟩
  simp [FatTree.pathTiers, hp, ht]

/-- The requirement follows from the invariant and `Qbest` at the edge routers. -/
theorem Sol.requirement (Y : Fin network.size → RouterState)
    (hInv : ∀ v, G.Inv v (Y v)) (hQ : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) :
    EdgeValleyFreeDespiteFailures.Requirement network Y := by
  intro i hi
  have hrole := role_edge network rfl i hi
  have hmem : (i, Pr.best) ∈ targets := by
    unfold targets
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
    rcases hrole with h | h | h <;> simp [h]
  have hq : Qbest (roleOf i) (Y i) := hQ _ hmem
  have hInvi : Inv i (Y i) := hInv i
  have hfit : ∀ r, FatTree.Selects (Y i) r → P i r := fun r hr =>
    (Every.ofKeepsP hInvi.1).2.2.1 r hr.1 (by simp [InBlock, block, hr.2])
  have ht : FatTree.tier (FatTree.hostOf network i) = some 0 := hi
  rcases hrole with h | h | h
  · rw [h] at hq
    obtain ⟨r, hr, hrn, -⟩ := hq
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    have hf : Iface .e00 r' := h ▸ hfit r' hr'
    rcases hf with ⟨hb, -, -⟩ | ⟨a, ha, -, -, -, -, hre, -⟩
    · exact valleyFree_nil ht (by simp [Route.asPath, hb])
    · exact valleyFree_e00 ht ha hre
  · rw [h] at hq
    obtain ⟨⟨r, hr, hrn, -⟩, hall⟩ := hq
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    have hf : Iface .e0 r' := h ▸ hfit r' hr'
    obtain ⟨a, ha, hl⟩ := hf
    have hlen := hall r' (Or.inr hr'.1) hr'.2 a ha
    exact valleyFree_e0 ht ha hlen (hl.2.2.2.2.2.2.2.2.2.2 hlen)
  · rw [h] at hq
    obtain ⟨⟨r, hr, hrn, -⟩, hall⟩ := hq
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    have hf : Iface .e r' := h ▸ hfit r' hr'
    obtain ⟨a, ha, hl⟩ := hf
    have hlen := hall r' (Or.inr hr'.1) hr'.2 a ha
    exact valleyFree_e ht ha hlen (hl.2.2.2.2.2.2.2.2.2.2 hlen)

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  refine G.eventuallyStable_chains (X := network.init) (fun _ => G.inv_empty _) targets 9 cert
    (fun f hf => List.all_eq_true.mp chains_check f hf) _ Sol.requirement (bothWays network F) F hk
    ?_
  intro x hx
  unfold bothWays at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, hs⟩ := hF (i, j) hij
  have hne : i ≠ j := by
    intro h
    exact no_self_link network rfl i l hl (hs.trans (congrArg Fin.val h).symm)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩

end FatTree.Plain.K20
