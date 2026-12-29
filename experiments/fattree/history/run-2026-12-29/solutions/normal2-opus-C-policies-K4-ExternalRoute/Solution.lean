import Crush.Frontend.Tactic
import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Table0
import experiments.fattree.runs.trial.Table1
import experiments.fattree.runs.trial.Table2
import experiments.fattree.runs.trial.Table3

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is a `ReachSpec` (`Iface.lean`): interfaces by tier and facets for the case `(d, t, s)`; the
solver proves the conditions of every link and every import from the WAN (`Table<j>.lean`, by
`link_classes`); `ReachSpec.eventuallyStable` builds the converges-before graph (`PrefixProof`) and
concludes. What is left here: the setting gives what the interfaces assume of the announcements, and
the interfaces give the requirement.
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

namespace Trial

theorem table_ok : ∀ l ∈ table.links, table.Vc l := by
  refine LinkTable.vc_of_parts (n := 4) (fun l => l.receiver) ?_ (by decide)
  intro j hj
  match j, hj with
  | 0, _ => exact table0_ok
  | 1, _ => exact table1_ok
  | 2, _ => exact table2_ok
  | 3, _ => exact table3_ok

theorem net_ok : spec.netOk network = true := by native_decide

theorem reach_ok : spec.reachOk network 3 (fun i => tierOf i == 0) = true := by native_decide

theorem base_ok : network.baseIn ownBlocks = true := by native_decide

theorem gateway_tier : ∀ i : Fin network.size, tierOf i.val = 3 → tier (hostOf network i) = some 3 := by
  native_decide

theorem branch_tier : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → tierOf i.val = 0 := by
  native_decide

theorem net_eq : network = Network.ofSnapshot spec.snapshot := by with_unfolding_all rfl

theorem I_bgp : ∀ k r, I k r → r.isBgpRoute = true ∧ r.nonRouting = false
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h => ⟨h.1, h.2.1⟩
  | _ + 4, _, h => h.elim

theorem I_ext : ∀ k r, I k r → r.communities.contains externalTag = true
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h => h.2.2.1
  | _ + 4, _, h => h.elim

theorem p1 : parsesTo (classRegex 1) reC1 = true := by native_decide
theorem p2 : parsesTo (classRegex 2) reC2 = true := by native_decide
theorem p3 : parsesTo (classRegex 3) reC3 = true := by native_decide
theorem p4 : parsesTo (classRegex 4) reC4 = true := by native_decide

theorem inClass_iff (r : Route) :
    (InClass 1 r ↔ reC1.find r.asPath.render = true) ∧ (InClass 2 r ↔ reC2.find r.asPath.render = true) ∧
    (InClass 3 r ↔ reC3.find r.asPath.render = true) ∧ (InClass 4 r ↔ reC4.find r.asPath.render = true) := by
  simp only [InClass, regexFind_of_parsesTo p1, regexFind_of_parsesTo p2, regexFind_of_parsesTo p3,
    regexFind_of_parsesTo p4]
  simp [pure, Except.pure]

theorem ofClass_iff {t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (r : Route) : OfClass t r ↔ J (10 + t) r := by
  obtain ⟨h1, h2, h3, h4⟩ := inClass_iff r
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  constructor
  · intro h
    have e1 := h 1 (by omega) (by omega)
    have e2 := h 2 (by omega) (by omega)
    have e3 := h 3 (by omega) (by omega)
    have e4 := h 4 (by omega) (by omega)
    rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; rw [h4] at e4
    rcases ht with rfl | rfl | rfl | rfl <;> simp_all [J]
  · intro h u hu1 hu4
    have hu : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;> simp_all [J]

theorem communitiesOf_eq (r : Route) : communitiesOf r = r.communities := rfl

theorem ofService_iff {s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (r : Route) :
    OfService s r ↔ J (20 + s) r := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  constructor
  · intro h
    have e1 := h 1 (by omega) (by omega)
    have e2 := h 2 (by omega) (by omega)
    have e3 := h 3 (by omega) (by omega)
    rw [communitiesOf_eq] at e1 e2 e3
    rcases hs with rfl | rfl | rfl <;> simp_all [J]
  · intro h u hu1 hu3
    have hu : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rw [communitiesOf_eq]
    rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> simp_all [J]

theorem inDest_iff {d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (r : Route) : InDest d r.network ↔ J d r := by
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> simp [J]

theorem mem_cases {d t s : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) : (d, t, s) ∈ cases := by
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl <;> decide

theorem announced_path {r : Route} (h : ∃ asns : List Nat, r.asPath = ((64500 :: asns).map AsSet.single).toArray ∧
    ∀ a ∈ asns, 0 < a ∧ a < 4200000000) : InRe r.asPath.render (pathRe 3).lang := by
  obtain ⟨asns, he, hb⟩ := h
  rw [he]
  exact inRe_path (inRe_literal (by decide)) fun b hb' =>
    inRe_lessThan (hb b hb').1 (hb b hb').2

end Trial

open Trial in
theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  refine ReachSpec.eventuallyStable (S := spec) (c := (d, t, s)) net_eq net_ok table_ok I_bgp
    (mem_cases hd1 hd4 ht1 ht4 hs1 hs3) (Network.base_ne base_ok hp) ?_ ?_ ?_ reach_ok _ ?_
  · -- announcements come with their sender's address as next hop
    intro i x hx a ha
    obtain ⟨network, asPath, communities, med, origin, he⟩ := hx.1 a ha
    rw [he]; rfl
  · -- the announcements of the prefix satisfy `M`
    intro i x hx a ha hn
    obtain ⟨network, asPath, communities, med, origin, he⟩ := hx.1 a ha
    obtain ⟨hc, hsv, hpath, hdown, hext, hne, hna⟩ := hx.2.1 a ha hn
    rw [communitiesOf_eq] at hdown hext hne hna
    refine ⟨?_, ?_, hext, hdown, hne, hna, announced_path hpath, (inDest_iff hd1 hd4 _).mp (hn ▸ hd),
      (ofClass_iff ht1 ht4 _).mp hc, (ofService_iff hs1 hs3 _).mp hsv⟩
    · rw [he]; rfl
    · rw [he]; rfl
  · -- the gateways hear the prefix from the WAN
    intro i x hi hx
    exact hx.2.2 (gateway_tier i (by simpa [spec] using hi))
  · -- the interfaces give the requirement
    intro X hreach hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hreach i (by simp [branch_tier i hi])
      exact ⟨r, hr, hn⟩
    · obtain ⟨hI, hJ⟩ := hP i r hr.1 hr.2
      refine ⟨by rw [communitiesOf_eq]; exact I_ext _ r hI, (ofClass_iff ht1 ht4 r).mpr ?_,
        (ofService_iff hs1 hs3 r).mpr ?_⟩
      · exact hJ _ (by simp [spec, facets])
      · exact hJ _ (by simp [spec, facets])

end Company.Policies.K4
