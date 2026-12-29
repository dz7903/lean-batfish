import experiments.fattree.runs.trial.Link

/-!
# Edges deliver every route of the sender's interface
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem preExport_ok {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) (heb : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) : ∃ pre, Bgp.preExport s r = some pre := by
  simp [Bgp.preExport, hb, hna, hne, heb, hm, guard, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList]

theorem containsAs_eq (a : Nat) (xs : List Nat) :
    Bgp.AsPath.containsAs (xs.map AsSet.single).toArray a = xs.contains a := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.any_toArray, List.any_cons, List.contains_cons] at ih ⊢
    rw [ih]
    have : (AsSet.single x).asns = #[x] := rfl
    rw [this]
    by_cases h : a = x
    · subst h; simp
    · have : (a == x) = false := by simpa using h
      simp [this, h]

section
variable (hnet : netOK = true)

include hnet in
/-- **An edge delivers.** -/
theorem edge_ok_of {p : Prefix} {t : Nat} {d : Nat} (hd : d < N.size) {l : BgpLink}
    (hl : l ∈ (N.routers[d]'hd).bgpLinks) (hs : l.sender < N.size) (hok : edgeOK t d l = true)
    {r : Route} (hr : Pt p t l.sender r) :
    ∃ z, Smt.transfer (N.routers[l.sender]'hs).config (N.routers[d]'hd).config l.session r = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp := by
  obtain ⟨hEb, hSC, hSE, hAR, hTok⟩ := linkFacts hnet hd hl
  have hEb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hEb
  obtain ⟨Nl, asns, hpath, hNl, hw⟩ := hr.path
  have hPath : PathOf t r.asPath := ⟨Nl, asns, hpath, fun a ha => aboveTok hnet hs (hNl a ha), hw⟩
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp hr.bgp
  have hcomm : r.communities = attrs.communities := by simp [Route.communities, hb]
  obtain ⟨pre, hpre⟩ := preExport_ok (s := l.session.reverse) hb (by rw [← hcomm]; exact hr.noAdv)
    (by rw [← hcomm]; exact hr.noExp) hEb' hAR
  unfold edgeOK at hok
  rw [dif_pos ⟨hs, hd⟩] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hnab, hne⟩, hge⟩, hok⟩ := hok
  cases hpol : (N.routers[l.sender]'hs).config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
  | none => simp [exportOuts, hpol] at hok
  | some pol =>
    simp only [exportOuts, hpol] at hok
    split at hok
    · cases hok
    · rename_i outs houts
      have hG1 := good_orc (t := t) (hT hnet) (c := (N.routers[l.sender]'hs).config)
        (ctx := Bgp.policyContext (N.routers[l.sender]'hs).config l.session.reverse .out r) (orig := r) rfl rfl
        (by simp [Bgp.policyContext, fmt hnet hs]) rfl hPath (down := some !isGw l.sender) (ext := some true)
        (fun b hb => by cases hb; exact hr.down) (fun b hb => by cases hb; exact hr.ext)
      obtain ⟨o, ho⟩ := process_named_ok (polOK hnet hs) hpol (ctx := Bgp.policyContext (N.routers[l.sender]'hs).config
        l.session.reverse .out r) rfl pre
      obtain ⟨res, a, hm, hres, hout⟩ := process_sound hG1 ho houts
      have hall := (List.all_eq_true.mp hok) (res, a) hm
      simp only [Bool.and_eq_true] at hall
      obtain ⟨⟨hv, hlit⟩, himp⟩ := hall
      have hacc : o.accepted = true := by rw [hres, hv]
      have hex : Bgp.exportRoute (N.routers[l.sender]'hs).config l.session.reverse r =
          .ok (some (Bgp.postExport l.session.reverse r.nextHopIp? o.output)) := by
        unfold Bgp.exportRoute
        simp only [hpre, hpol, bind, Except.bind, ho, hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
          Except.pure]
      rw [hout] at hex
      have hE := exported_facts hr hpre hEb' hSC hSE hlit
      generalize hE' : Bgp.postExport l.session.reverse r.nextHopIp? (applyWs r a.writes pre) = e at hex hE
      obtain ⟨attrs2, hb2⟩ := Option.isSome_iff_exists.mp hE.bgp
      have hloop : Bgp.AsPath.containsAs attrs2.asPath l.session.localAs = false := by
        have : e.asPath = attrs2.asPath := by simp [Route.asPath, hb2]
        rw [← this, hE.path, hpath]
        have : #[AsSet.single l.session.reverse.localAs] ++ (List.map AsSet.single (Nl ++ 64500 :: asns)).toArray =
            ((l.session.remoteAs :: Nl ++ 64500 :: asns).map AsSet.single).toArray := by
          simp [Bgp.Session.reverse]
        rw [this, containsAs_eq]
        simp only [List.cons_append, List.contains_cons, List.contains_append, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨fun h => hne h, ?_, ?_, ?_⟩
        · cases hc : Nl.contains l.session.localAs
          · rfl
          · exact absurd (List.contains_iff_mem.mpr (hNl _ (List.contains_iff_mem.mp hc))) (by simpa using hnab)
        · omega
        · cases hc : asns.contains l.session.localAs
          · rfl
          · have := (hw.1 _ (List.contains_iff_mem.mp hc)).2; omega
      have hnh : e.nextHopIp? = some l.session.remoteIp := by
        simp [Route.nextHopIp?, hE.nh, Bgp.Session.reverse]
      have hPathE : PathOf t e.asPath := by
        refine ⟨l.session.remoteAs :: Nl, asns, ?_, ?_, hw⟩
        · rw [hE.path, hpath]; simp [Bgp.Session.reverse]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hTok
          · exact aboveTok hnet hs (hNl x hx)
      have hG2 := good_orc (t := t) (hT hnet) (c := (N.routers[d]'hd).config)
        (ctx := Bgp.policyContext (N.routers[d]'hd).config l.session .in e) (orig := e) rfl rfl
        (by simp [Bgp.policyContext, fmt hnet hd]) rfl hPathE (down := some (downAfter (!isGw l.sender) a.writes))
        (ext := some true) (fun b hb => by cases hb; exact hE.down) (fun b hb => by cases hb; exact hE.ext)
      split at himp
      · cases himp
      · rename_i outs2 houts2
        have hbase := importBase_facts l.session e attrs2 l.session.remoteIp hb2
        rcases importOuts_cases houts2 with ⟨hnone, _⟩ | ⟨pol2, hpol2, hac2⟩
        · refine ⟨importBase l.session e attrs2 l.session.remoteIp, PrefixProof.transfer_eq hex ?_, hbase.2.2.2.2.2.2⟩
          unfold Bgp.importRoute
          simp [hb2, hloop, hnh, hnone, pure, Except.pure, importBase]
        · obtain ⟨name, _, hpol2'⟩ := Option.bind_eq_some_iff.mp hpol2
          obtain ⟨o2, ho2⟩ := process_named_ok (polOK hnet hd) hpol2' (ctx := Bgp.policyContext (N.routers[d]'hd).config
            l.session .in e) rfl (importBase l.session e attrs2 l.session.remoteIp)
          obtain ⟨res2, a2, hm2, hres2, hout2⟩ := process_sound hG2 ho2 hac2
          have hacc2 : o2.accepted = true := by rw [hres2]; exact (List.all_eq_true.mp himp) (res2, a2) hm2
          refine ⟨o2.output, PrefixProof.transfer_eq hex ?_, ?_⟩
          · unfold Bgp.importRoute
            simp only [hb2, hloop, hnh, Bool.false_eq_true, ↓reduceIte, hpol2, bind, Except.bind]
            have : process (Bgp.policyContext (N.routers[d]'hd).config l.session .in e) pol2
                (importBase l.session e attrs2 l.session.remoteIp) = .ok o2 := ho2
            simp only [importBase] at this
            rw [this]
            simp [hacc2, pure, Except.pure]
          · rw [hout2]
            exact (imported_facts (s := l.session) (nhip := l.session.remoteIp) hb2 a2.writes).2.2.2.2.2.1

end

end Company.Regions.K4.Trial
