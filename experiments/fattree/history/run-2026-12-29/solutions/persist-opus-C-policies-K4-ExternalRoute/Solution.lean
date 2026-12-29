import Crush.Frontend.Tactic
import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is a `ReachSpec` (`Spec.lean`): interfaces by tier and facets for the classes of the case, whose
conditions on every link and every import from the WAN the solver proves (`Links.lean`, `link_classes`);
`ReachSpec.eventuallyStable` concludes through `PrefixProof`, a converges-before graph. What is left here
is that the setting gives the announcements' interface and that the interfaces give the requirement.
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Company.Policies.K4.Trial

theorem net_ok : spec.netOk network = true := by native_decide
theorem reach_ok : spec.reachOk network 3 (fun i => decide (i < 16)) = true := by native_decide
theorem net_eq : network = Network.ofSnapshot spec.snapshot := by with_unfolding_all rfl
theorem base_in : network.baseIn ownBlocks = true := by native_decide
theorem gateways : ∀ i : Fin network.size, (tierOf i.val == 3) = true →
    tier (hostOf network i) = some 3 := by
  native_decide
theorem branches : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → i.val < 16 := by
  native_decide

theorem itf_bgp : ∀ k r, Itf k r → r.isBgpRoute = true ∧ r.nonRouting = false := by
  intro k r h
  unfold Itf at h
  split at h <;> exact ⟨h.1, h.2.1⟩

theorem itf_ext : ∀ k r, Itf k r → (communitiesOf r).contains externalTag = true := by
  intro k r h
  unfold Itf at h
  split at h <;> exact h.2.2.2.1

theorem inRe_64500 : InRe (toString 64500) (Re.str "64500").lang := rfl

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  refine ReachSpec.eventuallyStable (S := spec) (c := (d, t, s)) net_eq net_ok table_ok itf_bgp
    (mem_caseList hd1 hd4 ht1 ht4 hs1 hs3) (Network.base_ne base_in hp) ?_ ?_ ?_ reach_ok _ ?_
  · intro i x hx a ha
    obtain ⟨network, asPath, communities, med, origin, h⟩ := hx.1 a ha
    rw [h]; rfl
  · intro i x hx a ha hn
    obtain ⟨hc, hs, ⟨asns, hpath, hasns⟩, hdown, hext, hnoex, hnoadv⟩ := hx.2.1 a ha hn
    obtain ⟨network, asPath, communities, med, origin, h⟩ := hx.1 a ha
    refine ⟨⟨?_, ?_, ?_, hext, hdown, hnoex, hnoadv⟩, allOf_iff.mpr ?_⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [hpath]
      exact inRe_path inRe_64500 fun b hb => inRe_lessThan (hasns b hb).1 (hasns b hb).2
    · exact facets_of hd1 hd4 ht1 ht4 hs1 hs3 (by rw [hn]; exact hd) hc hs
  · intro i x hi hx
    exact hx.2.2 (gateways i hi)
  · intro X hreach hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hreach i (by simpa using branches i hi)
      exact ⟨r, hr, hn⟩
    · have h := hP i r hr.1 hr.2
      have hcs := class_service_of ht1 ht4 hs1 hs3 h.2
      exact ⟨itf_ext _ r h.1, hcs.1, hcs.2⟩

end Company.Policies.K4
