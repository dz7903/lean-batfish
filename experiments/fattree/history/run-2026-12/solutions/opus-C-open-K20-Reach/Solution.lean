import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.CB

/-!
# R for the fat tree with 20 pods, policy `open`

By the CB-graph `Sol.G` (`CB.lean`): its invariant keeps every router's routes for the
destination within a symbolic interface (`Defs.lean`, `Inv.lean`), whose link conditions the
SMT solver proves (`Links.lean`); its predicates `sel` say that each router selects a route of
its interface for the destination. The interfaces all say that the AS path ends with
`edge0_0`'s AS (or is empty, at `edge0_0`), so the selected routes were originated by
`edge0_0`.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 1000000

attribute [local irreducible] network snapshot

namespace Sol

theorem reOrig_parse : Regex.parse "(^| )4200000200$" = .ok reOrig :=
  parse_of_parsesTo (by native_decide)

theorem orig_lit : reOrig.find "4200000200" = true := by native_decide

theorem fromOrigin_of_P {i : Nat} {r : Route} (h : P i r) : FromOrigin r := by
  unfold P at h
  cases hk : kindAt i <;> rw [hk] at h
  · rcases h with ⟨hb, -, -⟩ | ⟨-, a, ha, hr, -⟩
    · left; simp [Route.asPath, hb]; rfl
    · left; simp [Route.asPath, ha, hr]
  all_goals
    obtain ⟨-, -, -, a, ha, hr⟩ := h
    right
    refine ⟨reOrig, reOrig_parse, ?_⟩
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
    simp_all [orig_lit]

end Sol

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  refine Sol.G.eventuallyStable (fun _ => keepsBlockP_empty) Sol.targets ?_ _ ?_
  · intro f hf
    simp only [Sol.targets, List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact connected_of_mem_closure (of_decide_eq_true (Sol.connected_all v))
  · intro Y hInv hQ i
    obtain ⟨r, hr, hn, -, -⟩ := hQ (i, .sel) (by simp [Sol.targets])
    refine ⟨⟨r, hr, hn⟩, fun r' ⟨hr', hn'⟩ => ?_⟩
    have hfit := (Every.ofKeepsP (hInv i)).2.2.1 r' hr' (by simp [InBlock, Sol.blk, hn'])
    exact Sol.fromOrigin_of_P hfit

end FatTree.Open.K20
