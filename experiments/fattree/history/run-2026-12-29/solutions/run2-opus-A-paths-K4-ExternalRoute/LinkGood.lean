import experiments.fattree.runs.trial.Transfer
import experiments.fattree.runs.trial.Class
import experiments.fattree.runs.trial.Facts

/-!
# A good route stays good across a session
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree

theorem find_frame {c : Configuration} (h : configFrameOk c = true) {name : String}
    {pol : RoutingPolicy} (hp : c.routingPolicies.find? name = some pol) :
    ∀ st ∈ pol.statements, stmtFrameOk st = true := by
  simp only [configFrameOk, Bool.and_eq_true] at h
  unfold NameMap.find? at hp
  obtain ⟨⟨n, q⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := Array.mem_of_find?_eq_some hq
  exact Array.all_eq_true'.mp (Array.all_eq_true'.mp h.2 _ hm)

theorem useOutput_false {c : Configuration} (h : configFrameOk c = true) :
    Policy.useOutputAttributesFor c = false := by
  simp only [configFrameOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

theorem frameOk_of_mem {r : Router} (hr : r ∈ network.routers) : configFrameOk r.config = true := by
  have := configFrameOk_all
  simp only [Array.all_eq_true'] at this
  exact this r hr

theorem tag_postExport {s : Bgp.Session} {nh : Option Ip} {o : Route}
    (hs : s.localEnd.af.capabilities.sendCommunity = true) (ht : Tagged o) :
    Tagged (Bgp.postExport s nh o) := by
  unfold Tagged communitiesOf at ht ⊢
  simp only [Bgp.postExport, hs, Bool.not_true, Option.map_some, Option.getD_some]
  have hst : Community.isStandard externalTag = true := rfl
  have htr : Community.isTransitive externalTag = true := rfl
  cases hb : o.bgp with
  | none => simp [hb, CommunitySet.contains] at ht
  | some a =>
    simp only [hb, Option.map_some, Option.getD_some] at ht
    simp only [Option.getD_some]
    unfold CommunitySet.contains at ht ⊢
    split <;> split <;> (try split) <;>
      simp_all [Bgp.dropNonTransitive, CommunitySet.filter, Array.mem_filter]

theorem shaped_cons {F : Nat} (hF : 4200000000 ≤ F ∧ F < 10000000000) {path : AsPath}
    (hs : Shaped path) : Shaped (#[AsSet.single F] ++ path) := by
  obtain ⟨pre, asns, rfl, hpre, hasns⟩ := hs
  refine ⟨F :: pre, asns, ?_, ?_, hasns⟩
  · simp
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hF
    · exact hpre a ha

theorem ofClass_cons {F : Nat} (hF : 4200000000 ≤ F ∧ F < 10000000000) {r z : Route}
    (hs : Shaped r.asPath) (hz : z.asPath = #[AsSet.single F] ++ r.asPath) {t : Nat}
    (hr : OfClass t r) : OfClass t z := by
  intro u h1 h8
  rw [← hr u h1 h8]
  unfold InClass
  rw [hz, class_prepend hF hs]

theorem link_good' {p : Prefix} {t : Nat} (i : Fin network.size)
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {r : Route} (hr : Good t r) (_hrn : r.network = p)
    {e : Route} (he : Bgp.exportRoute k.config l.session.reverse r = .ok (some e))
    {z : Route} (hz : Bgp.importRoute network.routers[i].config l.session e = .ok (some z)) :
    Good t z := by
  obtain ⟨hrt, hrc, hrs, hrnr, hrp, hrb, hrg⟩ := hr
  have hses := sessions
  simp only [Array.all_eq_true'] at hses
  have hses := hses _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [sessionsB, Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hses
  obtain ⟨⟨⟨heb, hsc⟩, hF1⟩, hF2⟩ := hses.1 l hl
  have hkc : configFrameOk k.config = true := frameOk_of_mem (Array.mem_of_getElem? hk)
  have hic : configFrameOk network.routers[i].config = true :=
    frameOk_of_mem (Array.getElem_mem (i := i.val) i.isLt)
  -- Export.
  obtain ⟨pre, pol, o, hpre, hpol, ho, _, rfl⟩ := export_parts he
  obtain ⟨hpa, hpc, hpg, hpnr, hpb, hpp⟩ := preExport_parts hpre
  obtain ⟨hoa, hog, hob, hot, _⟩ := process_frame ho hkc (find_frame hkc hpol)
    (useOutput_false hkc) hpb (fun _ => by unfold Tagged; rw [hpc]; exact hrt)
    (fun h => by simp only [Clean, Bgp.policyContext] at h ⊢; rw [hpc]; exact h)
  have hot := hot hrt
  have hreb : l.session.reverse.isEbgp = true := heb
  have hpnr' := Policy.process_nonRouting ho
  have hpp' := Policy.process_protocol ho
  -- What is sent.
  have het : Tagged (Bgp.postExport l.session.reverse r.nextHopIp? o.output) := tag_postExport hsc hot
  have hea : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath =
      #[AsSet.single l.session.reverse.localAs] ++ r.asPath := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hob
    have hob' : o.output.asPath = b.asPath := by simp [Route.asPath, hb]
    have h1 : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath =
        #[AsSet.single l.session.reverse.localAs] ++ b.asPath := by
      simp [Bgp.postExport, hreb, Route.asPath, hb]
    rw [h1, ← hob', hoa, hpa]
  have heg : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).generated = false := by
    simp [Bgp.postExport, hog, hpg, hrg]
  have henr : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).nonRouting = false := by
    simp [Bgp.postExport, hpnr', hpnr]
  generalize Bgp.postExport l.session.reverse r.nextHopIp? o.output = e at het hea heg henr hz
  -- Import.
  obtain ⟨b, nhip, hba, hbc, hbnr, hbp, hbb, hbg, _, _, _, hz⟩ := import_facts hz
  rcases hz with ⟨_, rfl⟩ | ⟨pol', o', hpol', ho', _, rfl⟩
  · exact ⟨by rw [hbc]; exact het, ofClass_cons ⟨hF1, hF2⟩ hrs (hba.trans hea) hrc,
      by rw [hba, hea]; exact shaped_cons ⟨hF1, hF2⟩ hrs, by rw [hbnr]; exact henr,
      by rw [hbp]; simp [heb], hbb, by rw [hbg]; exact heg⟩
  · have hpol'' : network.routers[i].config.routingPolicies.find?
        (l.session.localEnd.af.importPolicy.getD "") = some pol' := by
      cases hn : l.session.localEnd.af.importPolicy with
      | none => rw [hn] at hpol'; cases hpol'
      | some n => rw [hn] at hpol'; exact hpol'
    obtain ⟨hza, hzg, hzb, hzt, _⟩ := process_frame ho' hic (find_frame hic hpol'')
      (useOutput_false hic) hbb (fun _ => by unfold Tagged; rw [hbc]; exact het)
        (fun h => by simp only [Clean, Bgp.policyContext] at h ⊢; rw [hbc]; exact h)
    have hzt := hzt het
    exact ⟨hzt, ofClass_cons ⟨hF1, hF2⟩ hrs ((hza.trans hba).trans hea) hrc,
      by rw [hza, hba, hea]; exact shaped_cons ⟨hF1, hF2⟩ hrs,
      by rw [Policy.process_nonRouting ho', hbnr]; exact henr,
      by rw [Policy.process_protocol ho', hbp]; simp [heb], hzb, by rw [hzg, hbg]; exact heg⟩

/-- **What the cores accept from the WAN carries the WAN's mark** (the import policies from
the WAN add it on every path that accepts). -/
theorem wan_tags (i : Fin network.size) {e : Ip × Bgp.Session}
    (he : e ∈ network.routers[i].externalPeers) {pol : RoutingPolicy}
    (hpol : e.2.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? = some pol)
    {orig b : Route} {o : Policy.Outcome}
    (ho : Policy.process (Bgp.policyContext network.routers[i].config e.2 .in orig) pol b = .ok o)
    (hacc : o.accepted = true) : Tagged o.output := by
  sorry

theorem wan_good' {t : Nat} (i : Fin network.size)
    {a : Ip × Route} (ha : InOrder t a.2) (hann : ∃ n ap c m o, a.2 = announcement a.1 n ap c m o)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers)
    {z : Route} (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) :
    Good t z := by
  have hses := sessions
  simp only [Array.all_eq_true'] at hses
  have hses := hses _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [sessionsB, Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hses
  have heb := hses.2 e he
  have hic : configFrameOk network.routers[i].config = true :=
    frameOk_of_mem (Array.getElem_mem (i := i.val) i.isLt)
  obtain ⟨hcl, ⟨asns, hpath, hasns⟩, _, hnoext, _⟩ := ha
  obtain ⟨n, ap, c, m, o, hao⟩ := hann
  have hshape : Shaped a.2.asPath := ⟨[], asns, by simpa using hpath, by simp, hasns⟩
  obtain ⟨b, nhip, hba, hbc, hbnr, hbp, hbb, hbg, _, _, _, hz⟩ := import_facts hz
  have hanr : a.2.nonRouting = false := by rw [hao]; rfl
  have hag : a.2.generated = false := by rw [hao]; rfl
  have hcls : ∀ {y : Route}, y.asPath = a.2.asPath → OfClass t y := by
    intro y hy u h1 h8
    rw [← hcl u h1 h8]
    unfold InClass
    rw [hy]
  rcases hz with ⟨hnone, rfl⟩ | ⟨pol', o', hpol', ho', hacc, rfl⟩
  · -- Every session with the WAN has an import policy.
    have hw := wanPolicy
    simp only [Array.all_eq_true'] at hw
    have hw := hw _ (Array.getElem_mem (i := i.val) i.isLt)
    simp only [wanPolicyB, Array.all_eq_true'] at hw
    have hwe : (e.2.localEnd.af.importPolicy.bind
        network.routers[i].config.routingPolicies.find?).isSome = true := hw e he
    rw [hnone] at hwe
    cases hwe
  · have hpol'' : network.routers[i].config.routingPolicies.find?
        (e.2.localEnd.af.importPolicy.getD "") = some pol' := by
      cases hn : e.2.localEnd.af.importPolicy with
      | none => rw [hn] at hpol'; cases hpol'
      | some n => rw [hn] at hpol'; exact hpol'
    obtain ⟨hza, hzg, hzb, _, _⟩ := process_frame ho' hic (find_frame hic hpol'')
      (useOutput_false hic) hbb (fun h => absurd h (by simp only [Tagged, Bgp.policyContext]; rw [hnoext]; simp))
      (fun h => by simp only [Clean, Bgp.policyContext] at h ⊢; rw [hbc]; exact h)
    exact ⟨wan_tags i he hpol' ho' hacc, hcls (hza.trans hba), by rw [hza, hba]; exact hshape,
      by rw [Policy.process_nonRouting ho', hbnr]; exact hanr,
      by rw [Policy.process_protocol ho', hbp]; simp [heb], hzb, by rw [hzg, hbg]; exact hag⟩

theorem wan_held' {t : Nat} (i : Fin network.size)
    {a : Ip × Route} (ha : InOrder t a.2)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers)
    {z : Route} (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) :
    Held i z := by
  have hic : configFrameOk network.routers[i].config = true :=
    frameOk_of_mem (Array.getElem_mem (i := i.val) i.isLt)
  have hcore : tier (hostOf network i) = some 2 := wanCore i (by
    intro h0; rw [Array.size_eq_zero_iff] at h0; rw [h0] at he; simp at he)
  obtain ⟨_, ⟨asns, hpath, hasns⟩, _, hnoext, hnex, hnad⟩ := ha
  obtain ⟨b, nhip, hba, hbc, _, _, hbb, _, _, _, _, hz⟩ := import_facts hz
  rcases hz with ⟨hnone, rfl⟩ | ⟨pol', o', hpol', ho', hacc, rfl⟩
  · have hw := wanPolicy
    simp only [Array.all_eq_true'] at hw
    have hw := hw _ (Array.getElem_mem (i := i.val) i.isLt)
    simp only [wanPolicyB, Array.all_eq_true'] at hw
    have hwe : (e.2.localEnd.af.importPolicy.bind
        network.routers[i].config.routingPolicies.find?).isSome = true := hw e he
    rw [hnone] at hwe
    cases hwe
  · have hpol'' : network.routers[i].config.routingPolicies.find?
        (e.2.localEnd.af.importPolicy.getD "") = some pol' := by
      cases hn : e.2.localEnd.af.importPolicy with
      | none => rw [hn] at hpol'; cases hpol'
      | some n => rw [hn] at hpol'; exact hpol'
    obtain ⟨hza, _, _, _, hzc⟩ := process_frame ho' hic (find_frame hic hpol'')
      (useOutput_false hic) hbb
      (fun h => absurd h (by simp only [Tagged, Bgp.policyContext]; rw [hnoext]; simp))
      (fun h => by simp only [Clean, Bgp.policyContext] at h ⊢; rw [hbc]; exact h)
    have hzc := hzc ⟨hnex, hnad⟩
    refine ⟨hzc.1, hzc.2, fun _ => ⟨asns, by rw [hza, hba, hpath], fun x hx => (hasns x hx).2⟩,
      fun h => ?_, fun h => ?_⟩
    · unfold IsAggr at h; rw [hcore] at h; cases h
    · unfold IsEdge at h; rw [hcore] at h; cases h

end FatTree.Paths.K4.Trial
