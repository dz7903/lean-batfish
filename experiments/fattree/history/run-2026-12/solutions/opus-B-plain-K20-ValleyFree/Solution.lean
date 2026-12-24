import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.CB

/-!
# V for the fat tree with 20 pods, policy `plain`

Eventual stability comes from the CB-graph `Sol.graph` (`SystemCBGraph.eventuallyStable_chains`,
with no failed link). Its invariant and the converged predicate `route` of every router give
the requirement: every router selects a route for the destination, and the AS path of a route
an edge router selects is a walk to `edge0_0` as long as the router's distance, so its tiers
are those of a shortest path, which climb and then descend (`Sol.valleyFree_of`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network

theorem mapM_tiers (g : AsSet → Option Nat) (hg : ∀ a, g (AsSet.single a) = tierOfAs network a)
    (l : List Nat) : (l.map AsSet.single).reverse.mapM g = l.reverse.mapM (tierOfAs network) := by
  rw [← List.map_reverse, List.mapM_map]
  congr 1
  funext a
  exact hg a

/-- A route an edge router selects is valley-free. -/
theorem valleyFree_of (i : Fin n) (hi : IsEdge network i) (x : RouterState) (hinv : Inv i x)
    (hq : Q i .route x) (r : Route) (hs : Selects x r) : ValleyFree network i r := by
  obtain ⟨hr, hrd⟩ := hs
  have hlen := hq.2 r hr hrd
  obtain ⟨_, _, a, ha, _, l, hp, hw⟩ := (hinv.2.2.1 r hr hrd).attrs
  have hll : l.length = asDist (asv i) := by
    rw [asDist_asv i.2, ← hlen, asPath_of ha, hp, length_singles]
  have hshape := walk_shape _ _ hw hll
  have ht : tier network.routers[i].config.hostname = some 0 := hi
  have hpt : pathTiers network i r =
      (l.reverse.mapM (tierOfAs network)).map (· ++ [0]) := by
    unfold pathTiers
    rw [asPath_of ha, hp, List.toList_toArray, mapM_tiers _ (fun a => rfl)]
    show (do let ts ← l.reverse.mapM (tierOfAs network)
             let t ← tier network.routers[i].config.hostname
             pure (ts ++ [t])) = _
    rw [ht]
    cases l.reverse.mapM (tierOfAs network) <;> rfl
  rcases (facts i).shape ht with h | h | h
  · rw [h] at hshape
    have hl : l = [] := List.map_eq_nil_iff.mp hshape
    subst hl
    refine ⟨[0], by rw [hpt]; rfl, [0], [], by simp, by simp, by simp⟩
  · rw [h] at hshape
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hshape
    obtain ⟨h1, h2⟩ := hshape
    refine ⟨[0, 1, 0], ?_, [0, 1], [0], by simp, by decide, by decide⟩
    rw [hpt]
    simp [List.mapM_cons, h1, h2]
  · rw [h] at hshape
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp at hshape
    obtain ⟨h1, h2, h3, h4⟩ := hshape
    refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], by simp, by decide, by decide⟩
    rw [hpt]
    simp [List.mapM_cons, h1, h2, h3, h4]

/-- The requirement follows from the invariant and the converged predicates. -/
theorem requirement_of (Y : Fin n → RouterState) (hinv : ∀ v, graph.Inv v (Y v))
    (hq : ∀ f ∈ targets, graph.Q f.1 f.2 (Y f.1)) : EdgeValleyFree.Requirement network Y := by
  have hq' : ∀ v, Q v .route (Y v) := fun v =>
    hq (v, .route) (by simp [targets])
  refine ⟨fun i => ?_, fun i hi r hs => valleyFree_of i hi (Y i) (hinv i) (hq' i) r hs⟩
  obtain ⟨r, hr, hrd, _⟩ := (hq' i).1
  exact ⟨r, hr, hrd⟩

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] network

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  have h := Sol.graph.eventuallyStable_chains (X := network.init) (fun v => Sol.inv_empty v)
    Sol.targets 0 Sol.cert
    (fun f hf => List.all_eq_true.mp Sol.cert_ok f hf)
    (EdgeValleyFree.Requirement network) Sol.requirement_of [] [] (by simp) (by simp)
  intro ψ hψ env henv
  exact h ψ (hψ.fairExcept []) env henv

end FatTree.Plain.K20
