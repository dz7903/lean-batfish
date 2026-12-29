import experiments.fattree.runs.trial.Gaps

/-! # The conditions on links and imports of `PrefixProof` -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.CommEval FatTree.Paths.K4.Xfer

theorem upAses_fabric : ∀ d < 3, ∀ a ∈ upAses d, 4200000000 ≤ a ∧ a < 4300000000 := by
  have : ((List.range 3).all fun d => (upAses d).all fun a => decide (4200000000 ≤ a ∧ a < 4300000000)) = true := by
    native_decide
  intro d hd a ha
  have := List.all_eq_true.mp (List.all_eq_true.mp this d (List.mem_range.mpr hd)) a ha
  simpa using this

theorem upAses_mono {k k' : Nat} (h : k ≤ k') {a : Nat} (ha : a ∈ upAses k) : a ∈ upAses k' := by
  simp only [upAses, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha ⊢
  obtain ⟨i, ⟨hi, hd⟩, rfl⟩ := ha
  exact ⟨i, ⟨hi, by omega⟩, rfl⟩

theorem depth_lt (i : Nat) : depth i < 3 := by unfold depth; split <;> (try split) <;> omega
theorem containsAs_map (xs : List Nat) (a : Nat) :
    Bgp.AsPath.containsAs ((xs.map AsSet.single).toArray) a = decide (a ∈ xs) := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, List.any_toArray, List.any_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, ih, List.mem_cons, Function.comp_apply, AsSet.single]
    by_cases h : a = x <;> simp [h, Eq.comm]



variable (p : Prefix) (t : Nat)

theorem ofClass_congr {t : Nat} {r z : Route} (h : z.asPath = r.asPath) (hc : OfClass t r) : OfClass t z := by
  unfold OfClass InClass at *; rw [h]; exact hc

theorem input_fits_ok : ∀ (i : Fin network.size) x, Announced network p t i x → ∀ a ∈ x, a.2.network = p →
    ∀ s, (a.1, s) ∈ network.routers[i].externalPeers →
    ∀ z, Bgp.importRoute network.routers[i].config s a.2 = .ok (some z) → Pt p t i z := by
  intro i x hx a ha hnet s hs z hz
  have hw := List.all_eq_true.mp wanCheck_all i (List.mem_finRange i)
  simp only [wanCheck] at hw
  split at hw
  · simp only [Array.isEmpty_iff] at hw; rw [hw] at hs; simp at hs
  rename_i hcore
  have hw' := Array.all_eq_true'.mp hw _ hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw'
  obtain ⟨⟨hU, hbig⟩, hpolc⟩ := hw'
  have hord := hx.2.1 a ha hnet
  obtain ⟨n, ap, cs, med, org, hann⟩ := hx.1 a ha
  obtain ⟨attrs, nhip, hb, hloop, hnh, himp⟩ := import_parts hz
  rcases himp with ⟨hnone, _⟩ | ⟨pol, o, hpol, ho, hacc, rfl⟩
  · rw [hnone] at hpolc; cases hpolc
  rw [hpol] at hpolc
  simp only [Bool.and_eq_true] at hpolc
  obtain ⟨⟨_, hisSome⟩, _⟩ := hpolc
  obtain ⟨_, _, _, he1, hc1⟩ := process_res (ctx := Bgp.policyContext network.routers[i].config s .in a.2)
    (O := O0) (K := Kall) hisSome (O0_ok _) (by simp only [Bgp.policyContext]; simpa using hU) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, importBase, Route.communities, hb]) ho
  have bcomm : (importBase s a.2 attrs nhip).communities = a.2.communities := by
    simp [importBase, Route.communities, hb]
  have zpath : o.output.asPath = a.2.asPath := by
    rw [← erase_asPath, he1, erase_asPath]; simp [importBase, Route.asPath, hb]
  obtain ⟨hcls, ⟨asns, hasp, hasns⟩, hd, he, hne, hna⟩ := hord
  have hdepth : depth i.val = 0 := by simpa using hcore
  refine ⟨?_, ?_, ?_, ?_, wan_ext ⟨_, hs⟩ hz, ?_, ?_, ?_, ?_, ofClass_congr zpath hcls⟩
  · rw [← erase_network, he1, erase_network]; simpa [importBase] using hnet
  · rw [← erase_isSome, he1, erase_isSome]; simp [importBase]
  · rw [← erase_generated, he1, erase_generated]; simp [importBase, hann, announcement]
  · rw [← erase_nonRouting, he1, erase_nonRouting]; simp [importBase, hann, announcement]
  · cases hz' : o.output.communities.contains Bgp.noExport
    · rfl
    · rcases hc1.2 _ hz' with h' | h'
      · rw [bcomm] at h'; exact absurd h' (by simpa [communitiesOf, Route.communities] using hne)
      · exact absurd h' Kall_noExport
  · cases hz' : o.output.communities.contains Bgp.noAdvertise
    · rfl
    · rcases hc1.2 _ hz' with h' | h'
      · rw [bcomm] at h'; exact absurd h' (by simpa [communitiesOf, Route.communities] using hna)
      · exact absurd h' Kall_noAdvertise
  · intro h0; exact absurd hdepth h0
  · refine ⟨[], asns, ?_, by simp, hasns⟩
    rw [zpath, hasp]; simp

theorem link_fits_ok : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks, ∀ h : l.sender < network.size,
    ∀ r, Pt p t l.sender r → r.network = p →
    ∀ z, Smt.transfer network.routers[l.sender].config network.routers[i].config l.session r = .ok (some z) →
      Pt p t i z := by
  intro i l hl h r hr _ z hz
  have hc := linkCheck_of hl
  have hget : network.routers[l.sender]? = some network.routers[l.sender] := Array.getElem?_eq_getElem h
  simp only [linkCheck, hget, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hE, hUu⟩, hUv⟩, hEx⟩, hIm⟩, hS⟩, hdir⟩ := hc
  by_cases hd : isDown i l = true
  · simp only [hd, ite_true] at hdir
    have hEx' : ∀ pe, network.routers[l.sender].config.routingPolicies.find?
        l.session.reverse.localEnd.af.exportPolicy = some pe →
        (aCall network.routers[l.sender].config O0 Kall policyFuel pe).isSome = true := by
      intro pe hpe; rw [hpe] at hEx; exact hEx
    have hIm' : ∀ pol, l.session.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? =
        some pol → (aCall network.routers[i].config O0 Kall policyFuel pol).isSome = true := by
      intro pol hpol; rw [hpol] at hIm; exact hIm
    obtain ⟨zn, zg, znr, zb, zpath, _, zin, zout⟩ := xfer_facts hz hE hUu hUv hEx' hIm' hS
    have hdl : depth l.sender + 1 = depth i := by simpa [isDown] using hd
    obtain ⟨F, asns, hpath, hF, hasns⟩ := hr.path
    have hrem : l.session.remoteAs ∈ upAses (depth i) := by simpa using hdir
    refine ⟨zn.trans hr.net, zb, zg.trans hr.gen, znr, zin _ rfl hr.ext, ?_, ?_, ?_, ?_, ?_⟩
    · cases hz' : z.communities.contains Bgp.noExport
      · rfl
      · rcases zout _ hz' with h' | h'
        · rw [hr.noexp] at h'; cases h'
        · exact absurd h' Kall_noExport
    · cases hz' : z.communities.contains Bgp.noAdvertise
      · rfl
      · rcases zout _ hz' with h' | h'
        · rw [hr.noadv] at h'; cases h'
        · exact absurd h' Kall_noAdvertise
    · intro _
      by_cases hcore : depth l.sender = 0
      · exact core_down hl h hcore (by omega) hz
      · exact zin _ rfl (hr.down hcore)
    · refine ⟨l.session.remoteAs :: F, asns, ?_, ?_, hasns⟩
      · rw [zpath, hpath]; simp
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hrem
        · exact upAses_mono (by omega) (hF a ha)
    · refine cls_prepend zpath (upAses_fabric _ (depth_lt _) _ hrem) ⟨F, asns, hpath, ?_, hasns⟩ hr.cls
      intro x hx
      exact upAses_fabric _ (depth_lt _) _ (hF x hx)
  · simp only [hd, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hdir
    obtain ⟨⟨hup, hdown⟩, hrej⟩ := hdir
    exfalso
    obtain ⟨e, hex, _⟩ := LeanBatfish.Model.PrefixProof.of_transfer hz
    cases hpe : network.routers[l.sender].config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
    | none => rw [hpe] at hrej; cases hrej
    | some pe =>
      rw [hpe] at hrej
      obtain ⟨L, hL, hall⟩ := (Option.any_eq_true _ _).mp hrej
      obtain ⟨ed, hed, hedh⟩ := (Option.any_eq_true _ _).mp hdown
      exact export_rejected hpe hL hall (OD_ok (e := ed) hed hedh (hr.down (by omega))) hUu hex

theorem root_ok' (hp : External p) : ∀ i, rootB i = true → ∀ x, Announced network p t i x → ∃ a ∈ x, a.2.network = p ∧
    (∃ e ∈ network.routers[i].externalPeers, e.1 = a.1) ∧
    ∀ e ∈ network.routers[i].externalPeers, e.1 = a.1 →
      ∃ z, Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z) ∧ z.nextHop = .ip e.1 := by
  intro i hi x hx
  have hcore : IsCore network i := by
    have := List.all_eq_true.mp depth_ok i (List.mem_finRange i)
    have hd : depth i.val = 0 := by simpa [rootB] using hi
    simp only [IsCore]
    revert this
    split <;> simp_all
  obtain ⟨a, ha, hnet, hpeer⟩ := hx.2.2 hcore
  refine ⟨a, ha, hnet, hpeer, fun e he hea => ?_⟩
  have hw := List.all_eq_true.mp wanCheck_all i (List.mem_finRange i)
  simp only [wanCheck] at hw
  split at hw
  · simp only [Array.isEmpty_iff] at hw; rw [hw] at he; simp at he
  have hw' := Array.all_eq_true'.mp hw _ he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw'
  obtain ⟨⟨hU, hbig⟩, hpolc⟩ := hw'
  have hord := hx.2.1 a ha hnet
  obtain ⟨n, ap, cs, med, org, hann⟩ := hx.1 a ha
  obtain ⟨asns, hasp, hasns⟩ := hord.2.1
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp (show a.2.bgp.isSome = true by rw [hann]; rfl)
  have hap : attrs.asPath = a.2.asPath := by simp [Route.asPath, hb]
  have hloop : Bgp.AsPath.containsAs attrs.asPath e.2.localAs = false := by
    rw [hap, hasp, containsAs_map]
    simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
    exact ⟨by omega, fun h => by have := (hasns _ h).2; omega⟩
  have hnh : a.2.nextHopIp? = some e.1 := by rw [hann, hea]; rfl
  cases hpol : e.2.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? with
  | none => rw [hpol] at hpolc; cases hpolc
  | some pol =>
  rw [hpol] at hpolc
  simp only [Bool.and_eq_true] at hpolc
  obtain ⟨⟨hok, _⟩, hall⟩ := hpolc
  obtain ⟨o, ho⟩ := Policy.process_ok (ctx := Bgp.policyContext network.routers[i].config e.2 .in a.2)
    (output := importBase e.2 a.2 attrs e.1) hok
  obtain ⟨L, hL, hLall⟩ := (Option.any_eq_true _ _).mp hall
  obtain ⟨r1, hr1, hv, he1, _⟩ := process_res (ctx := Bgp.policyContext network.routers[i].config e.2 .in a.2)
    (O := OW) (K := Kall) (by simp only [Bgp.policyContext]; rw [hL]; rfl)
    (wan_oracle_ok hp ⟨e.1, he⟩ hnet hord) (by simp only [Bgp.policyContext]; simpa using hU)
    (by simp [Bgp.policyContext]) (by simp [Bgp.policyContext, importBase, Route.communities, hb]) ho
  have hacc : o.accepted = true := by
    simp only [Bgp.policyContext, hL, Option.getD_some] at hr1
    rw [hv]; simpa using List.all_eq_true.mp hLall r1 hr1
  refine ⟨o.output, import_of hb hloop hnh hpol ho hacc, ?_⟩
  rw [← erase_nextHop, he1, erase_nextHop]; rfl

theorem Ot_ok {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) (j : Fin network.size) {ctx : Policy.Context}
    (hcfg : ctx.config = network.routers[j].config)
    (hr : ∃ F asns : List Nat, ctx.original.asPath = ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
      (∀ x ∈ F, 4200000000 ≤ x ∧ x < 4300000000) ∧ ∀ x ∈ asns, 0 < x ∧ x < 4200000000)
    (hc : OfClass t ctx.original) : OracleOk (Ot ctx.config t) ctx := by
  refine ⟨?_, by simp [Ot], by simp [Ot]⟩
  intro n b hn
  simp only [Ot] at hn
  split at hn
  · cases hn
  · rename_i hne
    cases hl : ctx.config.asPathAccessLists.find? n with
    | none => rw [hl] at hn; cases hn
    | some l =>
      rw [hl] at hn
      refine ⟨l, rfl, ?_⟩
      rw [hcfg] at hl
      rw [lists_by_class h1 h8 j (by simpa using hne) hl hr hc]
      simp only [Option.bind_some] at hn
      cases hp : l.permits (sample t) with
      | error e => rw [hp] at hn; cases hn
      | ok v => rw [hp] at hn; cases hn; rfl

set_option maxHeartbeats 2000000 in
theorem edge_ok' (h1 : 1 ≤ t) (h8 : t ≤ 8) : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks,
    edgeB t i l = true → ∀ h : l.sender < network.size, ∀ r, Pt p t l.sender r → r.network = p →
    ∃ z, Smt.transfer network.routers[l.sender].config network.routers[i].config l.session r = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp := by
  intro i l hl he h r hr _
  have hc := linkCheck_of hl
  have hec := edgeCheck_of h1 h8 hl he
  have hget : network.routers[l.sender]? = some network.routers[l.sender] := Array.getElem?_eq_getElem h
  simp only [linkCheck, hget, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hE, hUu⟩, hUv⟩, hEx⟩, hIm⟩, hS⟩, _⟩ := hc
  simp only [edgeCheck, hget, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hec
  obtain ⟨⟨⟨⟨⟨hmode, hnotup⟩, hbig⟩, hne⟩, hexp⟩, himp⟩ := hec
  have hdl : depth l.sender + 1 = depth i := by
    simp only [edgeB, Bool.and_eq_true, isDown, beq_iff_eq] at he; exact he.1
  obtain ⟨F, asns, hpath, hF, hasns⟩ := hr.path
  have hFfab : ∀ x ∈ F, 4200000000 ≤ x ∧ x < 4300000000 := fun x hx => upAses_fabric _ (depth_lt _) _ (hF x hx)
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp hr.bgp
  have hcomm : r.communities = attrs.communities := by simp [Route.communities, hb]
  have hE' : l.session.reverse.isEbgp = true := hE
  obtain ⟨pre, hpre⟩ := pre_some (S := l.session.reverse) hb hE' hmode (by rw [← hcomm]; exact hr.noadv)
    (by rw [← hcomm]; exact hr.noexp)
  obtain ⟨_, _, pc, _, _, _, _⟩ := pre_facts hpre
  -- the export
  cases hpe : network.routers[l.sender].config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
  | none => rw [hpe] at hexp; cases hexp
  | some pe =>
  rw [hpe] at hexp hEx
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨hok, hall⟩ := hexp
  have hOt : OracleOk (Ot network.routers[l.sender].config t)
      (Bgp.policyContext network.routers[l.sender].config l.session.reverse .out r) :=
    Ot_ok (ctx := Bgp.policyContext network.routers[l.sender].config l.session.reverse .out r) h1 h8
      ⟨l.sender, h⟩ (by simp [Bgp.policyContext]) ⟨F, asns, hpath, hFfab, hasns⟩ hr.cls
  obtain ⟨o, ho⟩ := Policy.process_ok (ctx := Bgp.policyContext network.routers[l.sender].config
    l.session.reverse .out r) (output := pre) hok
  obtain ⟨r1, hr1, hv, _, _⟩ := process_res (ctx := Bgp.policyContext network.routers[l.sender].config
    l.session.reverse .out r) (O := Ot network.routers[l.sender].config t) (K := Kall)
    (by simp only [allTrue] at hall; obtain ⟨L, hL, _⟩ := (Option.any_eq_true _ _).mp hall
        simp [Bgp.policyContext, hL])
    hOt
    (by simp [Bgp.policyContext, hUu]) (by simp [Bgp.policyContext]) (by simp [Bgp.policyContext, pc]) ho
  have hacc : o.accepted = true := by
    simp only [allTrue] at hall
    obtain ⟨L, hL, hLall⟩ := (Option.any_eq_true _ _).mp hall
    simp only [Bgp.policyContext, hL, Option.getD_some] at hr1
    rw [hv]; simpa using List.all_eq_true.mp hLall r1 hr1
  have hex := export_of hpre hpe ho hacc
  obtain ⟨eb, epath, enh⟩ := export_facts (K := Kall) hex hE' hUu (fun pe' hpe' => by
    rw [hpe] at hpe'; cases hpe'; exact hEx)
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp eb
  have hepath : ea.asPath = (((l.session.remoteAs :: F) ++ 64500 :: asns).map AsSet.single).toArray := by
    have : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath = ea.asPath := by
      simp [Route.asPath, hea]
    rw [← this, epath, hpath]; simp [Bgp.Session.reverse]
  have hloop : Bgp.AsPath.containsAs ea.asPath l.session.localAs = false := by
    rw [hepath, containsAs_map]
    simp only [decide_eq_false_iff_not, List.mem_cons, List.mem_append, not_or]
    refine ⟨⟨hne, fun hF' => ?_⟩, by omega, fun ha => ?_⟩
    · have h3 := upAses_mono (k' := depth i.val) (by omega) (hF _ hF')
      have h4 : (upAses (depth i.val)).contains l.session.localAs = true := by simp [h3]
      rw [hnotup] at h4; cases h4
    · have := (hasns _ ha).2; omega
  have hnh : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).nextHopIp? = some l.session.remoteIp := by
    generalize Bgp.postExport l.session.reverse r.nextHopIp? o.output = e at enh ⊢
    simp only [Route.nextHopIp?, enh]; rfl
  have hEx' : ∀ pe', network.routers[l.sender].config.routingPolicies.find?
      l.session.reverse.localEnd.af.exportPolicy = some pe' →
      (aCall network.routers[l.sender].config O0 Kall policyFuel pe').isSome = true := by
    intro pe' hpe'; rw [hpe] at hpe'; cases hpe'; exact hEx
  have hIm' : ∀ pol, l.session.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? =
      some pol → (aCall network.routers[i].config O0 Kall policyFuel pol).isSome = true := by
    intro pol hpol; rw [hpol] at hIm; exact hIm
  suffices hz : ∃ z, Bgp.importRoute network.routers[i].config l.session
      (Bgp.postExport l.session.reverse r.nextHopIp? o.output) = .ok (some z) by
    obtain ⟨z, hz⟩ := hz
    have hT := LeanBatfish.Model.PrefixProof.transfer_eq hex hz
    exact ⟨z, hT, (xfer_facts hT hE hUu hUv hEx' hIm' hS).2.2.2.2.2.1⟩
  have hecls : OfClass t (Bgp.postExport l.session.reverse r.nextHopIp? o.output) :=
    cls_prepend epath (upAses_fabric _ (depth_lt _) _ (by
      have := linkCheck_of hl
      simp only [linkCheck, hget, Bool.and_eq_true] at this
      have h2 := this.2
      simp only [show isDown i l = true by simp [isDown, hdl], ite_true] at h2
      show l.session.remoteAs ∈ upAses (depth i.val)
      simpa using h2)) ⟨F, asns, hpath, hFfab, hasns⟩ hr.cls
  have heshape : ∃ F asns : List Nat, (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath =
      ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
      (∀ x ∈ F, 4200000000 ≤ x ∧ x < 4300000000) ∧ ∀ x ∈ asns, 0 < x ∧ x < 4200000000 := by
    refine ⟨l.session.remoteAs :: F, asns, ?_, ?_, hasns⟩
    · have : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath = ea.asPath := by
        simp [Route.asPath, hea]
      rw [this, hepath]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := linkCheck_of hl
        simp only [linkCheck, hget, Bool.and_eq_true] at this
        have h2 := this.2
        simp only [show isDown i l = true by simp [isDown, hdl], ite_true] at h2
        exact upAses_fabric _ (depth_lt _) _ (by simpa using h2)
      · exact hFfab x hx
  cases hpol : l.session.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? with
  | none => exact ⟨_, import_of_none hea hloop hnh hpol⟩
  | some pol =>
    rw [hpol] at himp
    simp only [Bool.and_eq_true] at himp
    obtain ⟨hok2, hall2⟩ := himp
    obtain ⟨o2, ho2⟩ := Policy.process_ok (ctx := Bgp.policyContext network.routers[i].config l.session .in
      (Bgp.postExport l.session.reverse r.nextHopIp? o.output))
      (output := importBase l.session (Bgp.postExport l.session.reverse r.nextHopIp? o.output) ea l.session.remoteIp)
      hok2
    have hOt2 : OracleOk (Ot network.routers[i].config t) (Bgp.policyContext network.routers[i].config l.session .in
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output)) :=
      Ot_ok (ctx := Bgp.policyContext network.routers[i].config l.session .in
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output)) h1 h8 i (by simp [Bgp.policyContext])
        heshape hecls
    obtain ⟨L, hL, hLall⟩ := (Option.any_eq_true _ _).mp hall2
    have a1 : (aCall (Bgp.policyContext network.routers[i].config l.session .in
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output)).config (Ot network.routers[i].config t) Kall
        policyFuel pol).isSome = true := by
      show (aCall network.routers[i].config _ _ _ _).isSome = true
      rw [hL]; rfl
    have a3 : (Bgp.policyContext network.routers[i].config l.session .in
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output)).useOutputAttributes = false := hUv
    have a5 : (Bgp.policyContext network.routers[i].config l.session .in
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output)).original.communities =
        (importBase l.session (Bgp.postExport l.session.reverse r.nextHopIp? o.output) ea
          l.session.remoteIp).communities := by
      show (Bgp.postExport l.session.reverse r.nextHopIp? o.output).communities = _
      generalize Bgp.postExport l.session.reverse r.nextHopIp? o.output = e at hea ⊢
      simp only [importBase, Route.communities, hea, Option.map_some, Option.getD_some]
    obtain ⟨r2, hr2, hv2, _, _⟩ := process_res a1 hOt2 a3 rfl a5 ho2
    have hacc2 : o2.accepted = true := by
      simp only [Bgp.policyContext, hL, Option.getD_some] at hr2
      rw [hv2]; simpa using List.all_eq_true.mp hLall r2 hr2
    exact ⟨_, import_of hea hloop hnh hpol ho2 hacc2⟩

end FatTree.Paths.K4
