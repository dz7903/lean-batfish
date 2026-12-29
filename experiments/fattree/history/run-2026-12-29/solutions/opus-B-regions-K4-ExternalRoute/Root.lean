import experiments.fattree.runs.trial.Edge

/-!
# What the gateways import from the WAN
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-! ## Prefix lists of the network's own blocks -/

theorem or_not_eq {x a nm : UInt32} (h : (x ||| ~~~nm) = ((a &&& ~~~(~~~nm)) ||| ~~~nm)) :
    (x &&& nm) = (a &&& nm) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at *
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases ha : a.toBitVec.getLsbD i <;> cases hm : nm.toBitVec.getLsbD i <;>
    simp_all

def ownNormal : Bool := Company.ownBlocks.all fun q => (q.addr.bits &&& netmask q.len) == q.addr.bits

theorem ownList_sound (hn : ownNormal = true) {l : RouteFilterList} (hl : ownList l = true) {p : Prefix}
    (hp : Company.External p) : l.permits p = false := by
  cases h : l.permits p
  · rfl
  · exfalso
    obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound h
    simp only [RouteFilterList.permitRanges, List.mem_map, List.mem_filter, beq_iff_eq] at hr
    obtain ⟨line, ⟨hline, hperm⟩, rfl⟩ := hr
    simp only [ownList, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    rcases hl line (Array.mem_toList_iff.mp hline) with h1 | ⟨q, hq, hw, hlen⟩
    · exact h1 hperm
    · simp only [NetRange.mem, IpWildcard.containsIp, Bool.and_eq_true, beq_iff_eq, SubRange.contains,
        decide_eq_true_eq] at hm
      obtain ⟨hm1, hm2, _⟩ := hm
      rw [hw] at hm1
      simp only [IpWildcard.ofPrefix, IpWildcard.make] at hm1
      have := or_not_eq hm1
      have hnorm : (q.addr.bits &&& netmask q.len) = q.addr.bits := by
        simp only [ownNormal, List.all_eq_true, beq_iff_eq] at hn; exact hn q hq
      rw [hnorm] at this
      have hc : q.containsPrefix p = true := by
        simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by rw [Fin.le_def]; omega, this⟩
      rw [hp q hq] at hc
      cases hc

/-! ## Regexes on the paths from the WAN -/

theorem regexValW_sound (hT : tableOK = true) {t : Nat} {R : String} {b : Bool}
    (hv : regexVal true t R = some b) {asns : List Nat} (hw : WanOK t asns) :
    regexFind R (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = .ok b := by
  have hp : PathOf t ((([] : List Nat) ++ 64500 :: asns).map AsSet.single).toArray := ⟨[], asns, rfl, by simp, hw⟩
  unfold regexVal at hv
  split at hv
  · rename_i k hk
    exact regexVal_sound hT (by unfold regexVal; rw [hk]; exact hv) hp
  · rename_i k hk
    exact regexVal_sound hT (by unfold regexVal; rw [hk]; exact hv) hp
  · rename_i hk
    exact regexVal_sound hT (by unfold regexVal; rw [hk]; exact hv) hp
  · rename_i hk
    cases hv
    obtain ⟨hc, _⟩ := tableOK_mem hT (lookup_mem hk)
    simp only [regexCheck] at hc
    split at hc
    · rename_i r1 ra h1 h2
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      have := render_eq_of_check hc (Nl := []) (by simp) hw.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at this
      rw [regexFind_of_parse h1, ← this]
      congr 1
      cases hf : (Regex.seq .empty (.chars (.single 'a'))).find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
      · rfl
      · exfalso
        rw [find_iff_sem (by decide)] at hf
        obtain ⟨i, j, _, k, hk0, hs⟩ := hf
        obtain ⟨hlt, hc', _⟩ := hs
        have hmem : (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList.toArray[k] ∈ pathChars := by
          have hcs := chars_mem [] asns (by simp) hw.1
          have e := render_chars [] asns
          simp only [List.nil_append] at e
          rw [show nchars [] = [] from rfl, List.nil_append] at e hcs
          simp only [List.getElem_toArray]
          exact hcs _ (e ▸ List.getElem_mem _)
        simp only [CharClass.contains, CharClass.single] at hc'
        revert hc'
        simp only [pathChars, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [← Array.any_toList] <;> decide
    · cases hc
  · cases hv

/-! ## The gateways' import -/

/-- What any gateway accepts from the WAN fits its interface. -/
def inputOK (t : Nat) (i : Nat) : Bool :=
  if h : i < N.size then
    let c := (N.routers[i]'h).config
    (N.routers[i]'h).externalPeers.all fun (_, s) =>
      match importOuts c (orc c true t (some false) (some false)) s with
      | none => false
      | some outs => outs.all fun (r, a) => !r.value ||
          (litOK a.writes && !downAfter false a.writes && extAfter false a.writes)
  else true

theorem good_orcW {c : Configuration} {t : Nat} {ctx : Context} {orig : Route} {p : Prefix} (hT : tableOK = true)
    (hown : ownNormal = true) (hc : ctx.config = c) (ho : ctx.original = orig) (hu : ctx.useOutputAttributes = false)
    (hk : ctx.outputKind = .bgp) {asns : List Nat} (hpath : orig.asPath = ((64500 :: asns).map AsSet.single).toArray)
    (hw : WanOK t asns) (hnet : orig.network = p) (hp : Company.External p)
    (hd : orig.communities.contains Company.downTag = false)
    (he : orig.communities.contains Company.externalTag = false) :
    Good c (orc c true t (some false) (some false)) ctx orig := by
  refine ⟨hc, ho, hu, hk, ?_, ?_, ?_⟩
  · intro name l b hl hb
    simp only [orc, hl, Option.bind_some] at hb
    rw [hpath, permits_eq]
    exact listGo_sound _ b hb fun line _ b' h => regexValW_sound hT h hw
  · intro name b hb
    simp only [orc, Option.bind_eq_some_iff] at hb
    obtain ⟨e, he', hv⟩ := hb
    exact commVal_sound (fun b h => by cases h; exact hd) (fun b h => by cases h; exact he) he' hv
  · intro name l b hl hb
    simp only [orc, ↓reduceIte, hl, Option.bind_some] at hb
    split at hb
    · rename_i hol; cases hb; rw [hnet]; exact ownList_sound hown hol hp
    · cases hb

/-- An announcement of the prefix, as the setting gives it. -/
structure Ann (p : Prefix) (t : Nat) (peer : Ip) (r : Route) : Prop where
  form : ∃ network asPath communities med origin, r = Company.announcement peer network asPath communities med origin
  net : r.network = p
  order : Company.InOrder t r

theorem ann_facts {p : Prefix} {t : Nat} {peer : Ip} {r : Route} (h : Ann p t peer r) :
    ∃ attrs asns, r.bgp = some attrs ∧ r.asPath = ((64500 :: asns).map AsSet.single).toArray ∧ WanOK t asns ∧
      r.nextHopIp? = some peer ∧ r.generated = false ∧ r.nonRouting = false ∧
      r.communities.contains Company.downTag = false ∧ r.communities.contains Company.externalTag = false ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false := by
  obtain ⟨network, asPath, communities, med, origin, rfl⟩ := h.form
  obtain ⟨hcl, ⟨asns, hpath, hasns⟩, hd, he, hne, hna⟩ := h.order
  refine ⟨_, asns, rfl, hpath, ⟨hasns, ?_⟩, rfl, rfl, rfl, hd, he, hna, hne⟩
  intro u hu1 hu6
  have := hcl u hu1 hu6
  simp only [Company.InClass] at this
  rw [hpath] at this
  exact this

theorem extAfter_eq (b : Bool) (ws : List W) :
    extAfter b ws = (match lastComms ws with | some lit => b || lit.contains Company.externalTag | none => b) := by
  unfold extAfter; cases lastComms ws <;> rfl

section
variable (hnet : netOK = true) (hown : ownNormal = true)

include hnet hown in
/-- What a gateway imports from the WAN fits its interface. -/
theorem import_fits_of {p : Prefix} (hp : Company.External p) {t : Nat} {i : Nat} (hi : i < N.size)
    (hgw : isGw i = true) (hin : inputOK t i = true) {peer : Ip} {s : Bgp.Session}
    (hs : (peer, s) ∈ (N.routers[i]'hi).externalPeers) {r : Route} (hr : Ann p t peer r) {z : Route}
    (hz : Bgp.importRoute (N.routers[i]'hi).config s r = .ok (some z)) : Pt p t i z := by
  obtain ⟨attrs0, asns, hb0, hpath, hw, hnh0, hgen, hnr, hd, he, hna, hne⟩ := ann_facts hr
  obtain ⟨attrs, nhip, hb, _, hnh, hcase⟩ := importRoute_some hz
  have hG := good_orcW (t := t) (hT hnet) hown (c := (N.routers[i]'hi).config)
    (ctx := Bgp.policyContext (N.routers[i]'hi).config s .in r) (orig := r) rfl rfl
    (by simp [Bgp.policyContext, fmt hnet hi]) rfl hpath hw hr.net hp hd he
  unfold inputOK at hin
  rw [dif_pos hi] at hin
  have hin' := (Array.all_eq_true'.mp hin) (peer, s) hs
  simp only at hin'
  split at hin'
  · cases hin'
  · rename_i outs houts
    obtain ⟨a2, r2, hm2, hv2, rfl⟩ : ∃ (a2 : AS) (r2 : Policy.Result), (r2, a2) ∈ outs ∧ r2.value = true ∧
        z = applyWs r a2.writes (importBase s r attrs nhip) := by
      rcases importOuts_cases houts with ⟨hnone, rfl⟩ | ⟨pol2, hpol2, hac2⟩
      · rcases hcase with ⟨_, rfl⟩ | ⟨pol, o, hp', _⟩
        · exact ⟨{}, { value := true }, List.mem_singleton_self _, rfl, rfl⟩
        · rw [hnone] at hp'; cases hp'
      · rcases hcase with ⟨hn, _⟩ | ⟨pol, o2, hp', ho2, hacc2, rfl⟩
        · rw [hpol2] at hn; cases hn
        · rw [hpol2] at hp'; cases hp'
          obtain ⟨r2, a2, hm2, hres2, hout2⟩ := process_sound hG ho2 hac2
          exact ⟨a2, r2, hm2, by rw [← hres2, hacc2], hout2⟩
    have h2 := (List.all_eq_true.mp hin') (r2, a2) hm2
    simp only [hv2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨hlit, hdown⟩, hext⟩ := h2
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := imported_facts (s := s) (nhip := nhip) hb a2.writes
    obtain ⟨la, le⟩ := litOK_iff a2.writes hlit
    refine ⟨by rw [i1, hr.net], i2, by rw [i3, hgen], by rw [i4, hnr], ⟨[], asns, by rw [i5, hpath]; rfl,
      by simp, hw⟩, ?_, ?_, ?_, ?_⟩
    · rw [i7 _ _ he]; rw [extAfter_eq] at hext; revert hext; cases lastComms a2.writes <;> simp
    · rw [i7 _ _ hd, hgw]; rw [downAfter_eq] at hdown; revert hdown; cases lastComms a2.writes <;> simp
    · rw [i7 _ _ hna, la]
    · rw [i7 _ _ hne, le]

include hnet hown in
/-- A root gateway imports the announcement of the prefix. -/
theorem import_root_of {p : Prefix} (hp : Company.External p) {t : Nat} {i : Nat} (hi : i < N.size)
    (hroot : rootOK t i = true) {peer : Ip} {s : Bgp.Session}
    (hs : (peer, s) ∈ (N.routers[i]'hi).externalPeers) {r : Route} (hr : Ann p t peer r) :
    ∃ z, Bgp.importRoute (N.routers[i]'hi).config s r = .ok (some z) ∧ z.nextHop = .ip peer := by
  obtain ⟨attrs, asns, hb, hpath, hw, hnh, hgen, hnr, hd, he, hna, hne⟩ := ann_facts hr
  have hG := good_orcW (t := t) (hT hnet) hown (c := (N.routers[i]'hi).config)
    (ctx := Bgp.policyContext (N.routers[i]'hi).config s .in r) (orig := r) rfl rfl
    (by simp [Bgp.policyContext, fmt hnet hi]) rfl hpath hw hr.net hp hd he
  unfold rootOK at hroot
  rw [dif_pos hi] at hroot
  simp only [Bool.and_eq_true] at hroot
  have hin' := (Array.all_eq_true'.mp hroot.2) (peer, s) hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin'
  obtain ⟨hge, hin'⟩ := hin'
  have hpa : r.asPath = attrs.asPath := by simp [Route.asPath, hb]
  have hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
    rw [← hpa, hpath, containsAs_eq]
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨by omega, ?_⟩
    cases hc : asns.contains s.localAs
    · rfl
    · have := (hw.1 _ (List.contains_iff_mem.mp hc)).2; omega
  split at hin'
  · cases hin'
  · rename_i outs houts
    rcases importOuts_cases houts with ⟨hnone, rfl⟩ | ⟨pol2, hpol2, hac2⟩
    · refine ⟨importBase s r attrs peer, ?_, (importBase_facts s r attrs peer hb).2.2.2.2.2.2⟩
      unfold Bgp.importRoute
      simp [hb, hloop, hnh, hnone, pure, Except.pure, importBase]
    · obtain ⟨name, _, hpol2'⟩ := Option.bind_eq_some_iff.mp hpol2
      obtain ⟨o2, ho2⟩ := process_named_ok (polOK hnet hi) hpol2' (ctx := Bgp.policyContext (N.routers[i]'hi).config
        s .in r) rfl (importBase s r attrs peer)
      obtain ⟨res2, a2, hm2, hres2, hout2⟩ := process_sound hG ho2 hac2
      have hacc2 : o2.accepted = true := by
        have := (List.all_eq_true.mp hin') (res2, a2) hm2
        simp only [Bool.and_eq_true] at this
        rw [hres2]; exact this.1.1.1
      refine ⟨o2.output, ?_, ?_⟩
      · unfold Bgp.importRoute
        simp only [hb, hloop, hnh, Bool.false_eq_true, ↓reduceIte, hpol2, bind, Except.bind]
        have : process (Bgp.policyContext (N.routers[i]'hi).config s .in r) pol2 (importBase s r attrs peer) = .ok o2 := ho2
        simp only [importBase] at this
        rw [this]
        simp [hacc2, pure, Except.pure]
      · rw [hout2]
        exact (imported_facts (s := s) (nhip := peer) hb a2.writes).2.2.2.2.2.1

end

end Company.Regions.K4.Trial
