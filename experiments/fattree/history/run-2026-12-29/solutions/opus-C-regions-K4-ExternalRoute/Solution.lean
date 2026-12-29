import Crush.Frontend.Tactic
import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Part3

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is a `ReachSpec` (`Spec`): interfaces by tier, facets by class of AS path. The solver
proves the conditions of every link and every import from outside (`Part0` to `Part3`, by
`link_classes`), and `ReachSpec.eventuallyStable` concludes through `PrefixProof` and its
converges-before graph. What is left (`Facts`): the setting gives `M`, the gateways get an
announcement, and the interfaces with the facets of the class give the requirement.
-/

namespace Company.Regions.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Sol

theorem table_ok : ∀ l ∈ (spec.table network).links, (spec.table network).Vc l :=
  LinkTable.vc_of_parts (n := 4) (fun l => l.receiver) (fun j hj => by
    match j, hj with
    | 0, _ => exact table0_ok
    | 1, _ => exact table1_ok
    | 2, _ => exact table2_ok
    | 3, _ => exact table3_ok) (by decide)

theorem net_eq : network = Network.ofSnapshot spec.snapshot := by with_unfolding_all rfl
theorem net_ok : spec.netOk network = true := by native_decide
theorem reach_ok : spec.reachOk network 3 (fun i => tierOf i == 0) = true := by native_decide

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hc : t ∈ spec.cases := by
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ReachSpec.eventuallyStable net_eq net_ok table_ok (fun _ _ h => ⟨h.1, h.2.1⟩) hc
    (Network.base_ne base_ok hp) ?_ (fun i x hx => m_of_announced hp hx) ?_ reach_ok _ ?_
  · intro i x hx a ha
    obtain ⟨_, _, _, _, _, he⟩ := hx.1 a ha
    rw [he]; rfl
  · intro i x hi hx
    exact hx.2.2 (gateway_of_root i hi)
  · intro X hreach hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hreach i (tier_of_branch i hi)
      exact ⟨r, hr, hn⟩
    · obtain ⟨hI, hf⟩ := hP i r hr.1 hr.2
      refine ⟨?_, ofClass_of_facets h1 h8 hf⟩
      have := hI.2.2.1
      rw [cExt_eq] at this
      exact this

end Company.Regions.K4
