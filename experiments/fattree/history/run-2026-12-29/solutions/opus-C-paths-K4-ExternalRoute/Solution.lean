import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links

/-!
# Every edge router reaches an external prefix (4 pods)

`ReachSpec.eventuallyStable` (through `PrefixProof` and its CB-graph), from the interfaces of
`Spec`, the solver's conditions of `Links` and the closed checks of `Facts`.
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree.Paths.K4.Trial

namespace Trial
theorem hnh_of (p : Prefix) (t : Nat) :
    ∀ i x, Announced network p t i x → ∀ a ∈ x, a.2.nextHop = .ip a.1 := by
  intro i x hx a ha
  obtain ⟨_, _, _, _, _, he⟩ := hx.1 a ha
  rw [he]; rfl

theorem wan_path {asns : List Nat} (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    InRe (AsPath.render ((64500 :: asns).map AsSet.single).toArray) wanRe.lang :=
  inRe_path (inRe_literal (by decide)) fun b hb => inRe_lessThan (h b hb).1 (h b hb).2

theorem hadm_of (p : Prefix) (hp : External p) (t : Nat) :
    ∀ i x, Announced network p t i x → ∀ a ∈ x, a.2.network = p → M t a.2 := by
  intro i x hx a ha hn
  obtain ⟨hx1, hx2, -⟩ := hx
  obtain ⟨net, asPath, comms, med, origin, he⟩ := hx1 a ha
  obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hd, hext, hne, hna⟩ := hx2 a ha hn
  have hperm : fabricList.permits a.2.network = false := by
    rw [hn]; exact RouteFilterList.permits_eq_false fabric_ok hp
  clear hx1 hx2 ha
  generalize a.2 = r at he hcls hpath hd hext hne hna hperm
  subst he
  have hpath' : asPath = ((64500 :: asns).map AsSet.single).toArray := hpath
  have hcls0 := (classOnly_iff t (announcement a.1 net asPath comms med origin)).mpr hcls
  have hw : InRe asPath.render wanRe.lang := by rw [hpath']; exact wan_path hasns
  refine ⟨hperm, ?_⟩
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨_, rfl, ?_⟩
  refine ⟨by rw [downC_eq]; exact hd, by rw [extC_eq]; exact hext, hne, hna, ?_, ?_⟩
  · exact hw
  · have e : (announcement a.1 net asPath comms med origin).asPath = asPath := rfl
    rw [e] at hcls0; exact hcls0

theorem hroot_of (p : Prefix) (t : Nat) : ∀ i x, spec.roots i.val = true → Announced network p t i x →
    ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ network.routers[i].externalPeers, e.1 = a.1 := by
  intro i x hi hx
  have hc : tierOf i.val = .core := by simpa [spec] using hi
  exact hx.2.2 ((tiers_ok i).1 hc)

theorem requirement (p : Prefix) (t : Nat) (X : network.system.States)
    (hreach : ∀ v : Fin network.size, (tierOf v.val == .edge) = true → ∃ r ∈ (X v).bgpBest, r.network = p)
    (hI : ∀ v : Fin network.size, ∀ r ∈ (X v).bgpBest, r.network = p → spec.I (spec.itf t v.val) r) :
    External.Requirement network p t X := by
  refine ⟨fun i hi => ?_, fun i r hs => ?_⟩
  · obtain ⟨r, hr, hn⟩ := hreach i (by simp [(tiers_ok i).2 hi])
    exact ⟨r, hr, hn⟩
  · have h := hI i r hs.1 hs.2
    simp only [spec] at h
    generalize tierOf i.val = tr at h
    have key : ∀ a, r.bgp = some a → a.communities.contains extC = true →
        ClassOnly t a.asPath.render →
        (communitiesOf r).contains externalTag = true ∧ OfClass t r := by
      intro a hb he hc
      refine ⟨by rw [← extC_eq]; simpa [communitiesOf, hb] using he, (classOnly_iff t r).mp ?_⟩
      simpa [Route.asPath, hb] using hc
    cases tr <;> simp only [Itf.I] at h
    · obtain ⟨_, _, a, hb, he, _, _, _, hc⟩ := h; exact key a hb he hc
    · obtain ⟨_, _, a, hb, he, _, _, _, _, hc⟩ := h; exact key a hb he hc
    · obtain ⟨_, _, a, hb, he, _, _, _, _, hc⟩ := h; exact key a hb he hc

end Trial

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hc : t ∈ spec.cases := by
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false]; omega
  exact ReachSpec.eventuallyStable Trial.net_eq Trial.net_ok table_ok Trial.itf_bgp hc
    (Network.base_ne Trial.base_ok hp) (Trial.hnh_of p t) (Trial.hadm_of p hp t) (Trial.hroot_of p t)
    Trial.reach_ok _ (Trial.requirement p t)

end FatTree.Paths.K4
