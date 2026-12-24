import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Dyn

/-!
# V for the 20-pod fat tree under `plain`

Every router eventually selects, for the destination, routes of the shortest AS-path length
only (`Sol.best_layer`, by induction on the distance to `edge0_0`), and every route a router
selects follows a walk of links back to `edge0_0` (`Sol.inv_always`). A shortest walk to an
edge router climbs and then descends (`Sol.walk_tiers`).
-/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model
attribute [local irreducible] FatTree.Plain.K20.network

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    FatTree.pathTiers network i r =
      (r.asPath.toList.reverse.mapM tf).bind fun ts =>
        (FatTree.tier (FatTree.hostOf network i)).bind fun t => some (ts ++ [t]) := rfl

theorem le_foldr_max {α : Type} (f : α → Nat) : ∀ (l : List α) (a : α), a ∈ l →
    f a ≤ l.foldr (fun i acc => max (f i) acc) 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.foldr_cons]; exact Nat.le_max_left _ _
    · simp only [List.foldr_cons]; exact Nat.le_trans (le_foldr_max f l a h) (Nat.le_max_right _ _)

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model
attribute [local irreducible] FatTree.Plain.K20.network

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  intro ψ hf env henv
  have hT : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      Sol.BestArr i.val (network.system.run ψ env network.init t i).bgpBest :=
    fun i => Sol.best_layer ψ hf env henv _ i rfl
  let Tf := fun i => Classical.choose (hT i)
  refine ⟨(List.finRange network.size).foldr (fun i acc => max (Tf i) acc) 0, fun t ht => ?_⟩
  have hb : ∀ i : Fin network.size, Sol.BestArr i.val (network.system.run ψ env network.init t i).bgpBest :=
    fun i => Classical.choose_spec (hT i) t
      (Nat.le_trans (Sol.le_foldr_max Tf _ i (List.mem_finRange i)) ht)
  refine ⟨fun i => ?_, fun i hedge r hr => ?_⟩
  · obtain ⟨⟨y, hy, hyd⟩, _⟩ := hb i
    exact ⟨y, hy, hyd⟩
  · have hi : i.val < 500 := Sol.size_eq ▸ i.isLt
    have hw := Sol.inv_always ψ env henv t i r hr.1 hr.2
    have hlen := ((hb i).2 r hr.1 hr.2).1
    rw [Sol.length_of_walk hw] at hlen
    obtain ⟨ts, hmap, _, hvf⟩ := Sol.walk_tiers r.asPath.toList i.val hi hw (by simpa using hlen)
    have htier : FatTree.tier (FatTree.hostOf network i) = some 0 := hedge
    have htier' : FatTree.tier (Sol.rt i.val).config.hostname = some 0 := by
      rw [← Sol.rt_eq]; exact htier
    have hvfi := (Sol.routerFacts hi).edge htier'
    have htn : Sol.tierN i.val = 0 := by simp [Sol.tierN, htier']
    refine ⟨ts ++ [0], ?_, htn ▸ hvf hvfi⟩
    rw [Sol.pathTiers_eq, hmap, htier]
    rfl

end FatTree.Plain.K20
