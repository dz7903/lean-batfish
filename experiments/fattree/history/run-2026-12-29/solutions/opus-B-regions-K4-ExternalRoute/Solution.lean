import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Root

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is a converges-before graph: `PrefixProof` (`LeanBatfishLib/CBGraph/Bgp`) builds it from
an interface for each router (`Pt`) and conditions on links, and `PrefixProof.eventuallyStable`
concludes. The conditions are proved from checks computed on the network (`Checks`, `Link`, `Edge`,
`Root`), through an abstract evaluator of route maps (`Policy`, `PolicySound`) and a decision
procedure for the AS-path regexes on rendered paths (`RegexSem`, `Deriv`, `Matcher`, `Explore`).
-/

namespace Company.Regions.K4

open LeanBatfish LeanBatfish.Model Company.Regions.K4.Trial

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hnet : netOK = true := by native_decide
  have hown : ownNormal = true := by native_decide
  have hplain : network.plainBgp = true := by native_decide
  have hbase : network.baseIn ownBlocks = true := by native_decide
  have hlinks : (List.range 6).all (fun t => (List.range network.size).all fun d =>
      ((network.routers[d]?).map fun r => r.bgpLinks.all (linkOK (t + 1) d)).getD true) = true := by
    native_decide
  have hinput : (List.range 6).all (fun t => (List.range network.size).all fun i =>
      !isGw i || inputOK (t + 1) i) = true := by native_decide
  have hreach : (List.range 6).all (fun t => network.reaches (fun i => rootOK (t + 1) i.val)
      (fun d l => edgeOK (t + 1) d.val l) 4 (fun i => tierOf i.val == 0)) = true := by native_decide
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have ht' : t' < 6 := by omega
  have hlinks' := (List.all_eq_true.mp hlinks) t' (List.mem_range.mpr ht')
  have hinput' := (List.all_eq_true.mp hinput) t' (List.mem_range.mpr ht')
  have hreach' := (List.all_eq_true.mp hreach) t' (List.mem_range.mpr ht')
  have hpeers : peersOK = true := by
    simp only [netOK, Bool.and_eq_true] at hnet; exact hnet.1.1.1.2
  have hgwI : ∀ i : Fin network.size, isGw i.val = true → IsGateway network i := by
    intro i h
    simp only [isGw, tierOf, i.isLt, ↓reduceDIte, beq_iff_eq] at h
    unfold IsGateway
    revert h
    cases tier (hostOf network i) <;> simp
  have hann : ∀ (i : Fin network.size) (x : Input), Announced network p (t' + 1) i x → ∀ a ∈ x,
      a.2.network = p → Ann p (t' + 1) a.1 a.2 := by
    intro i x hx a ha hn
    exact ⟨hx.1 a ha, hn, hx.2.1 a ha hn⟩
  let G : PrefixProof network (Announced network p (t' + 1)) p := {
    plain := hplain
    base := Network.base_ne hbase hp
    P := fun i r => Pt p (t' + 1) i r
    bgp := fun i r h => ⟨by simp [Route.isBgpRoute, h.bgp, h.gen], h.nr⟩
    input_nextHop := by
      intro i x hx a ha
      obtain ⟨_, _, _, _, _, h'⟩ := hx.1 a ha
      rw [h']; rfl
    input_fits := by
      intro i x hx a ha hn s hs z hz
      by_cases hgw : isGw i.val = true
      · have hin := (List.all_eq_true.mp hinput') i.val (List.mem_range.mpr i.isLt)
        simp only [hgw, Bool.not_true, Bool.false_or] at hin
        exact import_fits_of hnet hown hp i.isLt hgw hin hs (hann i x hx a ha hn) hz
      · exfalso
        have h0 := hpeers
        unfold peersOK at h0
        have h2 := (List.all_eq_true.mp h0) i.val (List.mem_range.mpr i.isLt)
        simp only [Bool.eq_false_iff.mpr hgw, Bool.false_or] at h2
        rw [Array.getElem?_eq_getElem i.isLt] at h2
        simp only [Option.map_some, Option.getD_some, Array.isEmpty_iff] at h2
        have hs' : (a.1, s) ∈ (network.routers[i.val]'i.isLt).externalPeers := hs
        rw [h2] at hs'
        simp at hs'
    link_fits := by
      intro i l hl hs r hr _ z hz
      have hchk := (List.all_eq_true.mp hlinks') i.val (List.mem_range.mpr i.isLt)
      simp only [Array.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some, Array.all_eq_true'] at hchk
      exact link_fits_of hnet i.isLt hl hs (hchk l hl) hr hz
    root := fun i => rootOK (t' + 1) i.val
    root_ok := by
      intro i hroot x hx
      have hgw : isGw i.val = true := by
        unfold rootOK at hroot; rw [dif_pos i.isLt] at hroot
        simp only [Bool.and_eq_true] at hroot; exact hroot.1.1
      obtain ⟨a, ha, hn, he⟩ := hx.2.2 (hgwI i hgw)
      refine ⟨a, ha, hn, he, fun e he' hea => ?_⟩
      have hann' := hann i x hx a ha hn
      rw [← hea] at hann'
      exact import_root_of hnet hown hp i.isLt hroot (peer := e.1) (s := e.2) he' hann'
    edge := fun d l => edgeOK (t' + 1) d.val l
    edge_ok := by
      intro i l hl hok hs r hr _
      exact edge_ok_of hnet i.isLt hl hs hok hr }
  refine G.eventuallyStable 4 (fun i => tierOf i.val == 0) hreach' _ ?_
  intro X hsel hP
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have : tierOf i.val == 0 := by
      simp only [tierOf, i.isLt, ↓reduceDIte, beq_iff_eq]
      unfold IsBranch at hi; rw [hi]; rfl
    obtain ⟨r, hr, hrn⟩ := hsel i this
    exact ⟨r, hr, hrn⟩
  · have hPr : Pt p (t' + 1) i r := hP i r hr.1 hr.2
    refine ⟨hPr.ext, fun u hu1 hu6 => ?_⟩
    obtain ⟨Nl, asns, hpath, hNl, hw⟩ := hPr.path
    unfold InClass
    rw [hpath, classRegex_prepend (hT hnet) hu1 hu6 (fun a ha => aboveTok hnet i.isLt (hNl a ha)) hw.1]
    exact hw.2 u hu1 hu6

end Company.Regions.K4
