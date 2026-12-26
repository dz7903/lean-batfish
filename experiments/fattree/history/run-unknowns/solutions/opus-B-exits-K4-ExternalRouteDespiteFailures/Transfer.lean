import experiments.fattree.runs.trial.Defs

/-!
# Routes through the policies of a link

`process_eq` runs a policy of the fragment through the pure evaluator; `applyAll_*` say what
edits change; `exportRoute_eq` and `importRoute_eq` give the export and the import of a route.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

set_option linter.unusedSimpArgs false

theorem process_eq {cfg : Configuration} {mem : Community → Option Bool} {pm : String → Bool}
    {pol : RoutingPolicy} {r : Result} {es : List Edit}
    (hp : pCall cfg mem pm false false policyFuel pol = some (r, es))
    {ctx : Context} {o : Route} (hcfg : ctx.config = cfg) (huo : ctx.useOutputAttributes = false)
    (hkind : ctx.outputKind = .bgp)
    (hmem : ∀ c b, mem c = some b → b = ctx.original.communities.contains c)
    (hpm : ∀ name l, cfg.routeFilterLists.find? name = some l → pm name = l.permits ctx.original.network) :
    process ctx pol o = .ok { accepted := r.value, output := applyAll ctx.original es o } := by
  have hg : PGood cfg mem pm false false ctx { output := o } :=
    ⟨hcfg, huo, hkind, rfl, rfl, rfl, rfl, hmem, hpm⟩
  have := (sound cfg mem pm false false policyFuel).2.1 pol r es hp ctx _ hg
  simp only [process, bind, Except.bind, StateT.run, ReaderT.run, this, pure, Except.pure]
  simp [edited]

/-! ## Edits -/

/-- What edits leave alone. -/
abbrev frame (r : Route) :=
  (r.network, r.nextHop, r.protocol, r.nonRouting, r.generated, r.admin, r.bgp.isSome,
    r.bgp.map (·.asPath))

theorem applyAll_frame (orig : Route) : ∀ (es : List Edit) (o : Route),
    frame (applyAll orig es o) = frame o
  | [], o => rfl
  | e :: es, o => by
    simp only [applyAll, List.foldl_cons] at *
    have := applyAll_frame orig es (e.apply orig o)
    simp only [applyAll] at this
    rw [this]
    cases e <;> cases hb : o.bgp <;> simp [Edit.apply, Route.modifyBgp, hb]

theorem lastL_cons_none {e : Edit} {es : List Edit} (h : lastL (e :: es) = none) : lastL es = none := by
  simp only [lastL] at h
  split at h
  · cases h
  · assumption

theorem applyAll_comms (orig : Route) : ∀ (es : List Edit) (o : Route), o.bgp.isSome = true →
    (applyAll orig es o).communities =
      match lastL es with
      | some L => addComms orig.communities L
      | none => o.communities
  | [], o, _ => rfl
  | e :: es, o, ho => by
    simp only [applyAll, List.foldl_cons]
    have hb : (e.apply orig o).bgp.isSome = true := by
      cases e <;> cases hb : o.bgp <;> simp_all [Edit.apply, Route.modifyBgp]
    have ih := applyAll_comms orig es (e.apply orig o) hb
    simp only [applyAll] at ih
    rw [ih]
    simp only [lastL]
    cases hl : lastL es with
    | some L => rfl
    | none =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ho
      cases e <;> simp [Edit.apply, Route.modifyBgp, Route.communities, ha]

/-! ## Profiles -/

/-- A route has profile `P` on the communities of `T`. -/
def HasProf (P : List Community) (x : Route) : Prop :=
  ∀ c ∈ T, x.communities.contains c = P.contains c

theorem memOf_sound {P : List Community} {x : Route} (h : HasProf P x) :
    ∀ c b, memOf P c = some b → b = x.communities.contains c := by
  intro c b hb
  simp only [memOf] at hb
  split at hb
  · rename_i hc
    simp only [Option.some.injEq] at hb
    rw [← hb, h c (List.contains_iff_mem.mp hc)]
  · cases hb

theorem contains_filter_T {f : Community → Bool} {c : Community} (hc : c ∈ T) :
    (T.filter f).contains c = f c := by
  cases hf : f c
  · apply Bool.eq_false_iff.mpr
    intro h
    have := List.mem_filter.mp (List.contains_iff_mem.mp h)
    rw [hf] at this; simp at this
  · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hc, hf⟩)

theorem hasProf_applyAll {P : List Community} {x o : Route} (hx : HasProf P x)
    (ho : o.communities = x.communities) (hb : o.bgp.isSome = true) (es : List Edit) :
    HasProf (after P es) (applyAll x es o) := by
  intro c hc
  rw [applyAll_comms x es o hb]
  unfold after
  cases hl : lastL es with
  | some L =>
    simp only []
    rw [contains_addComms, contains_filter_T hc, hx c hc]
  | none =>
    simp only []
    rw [ho, hx c hc]

/-! ## Export and import -/

/-- The sessions of the fabric: eBGP, sending standard communities only, with no restriction on
the AS path toward the peer. -/
structure SessOk (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  mode : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  comm : s.localEnd.af.capabilities.sendCommunity = true
  ext : s.localEnd.af.capabilities.sendExtendedCommunity = false

theorem preExport_eq {s : Bgp.Session} (hs : SessOk s) {x : Route} {attrs : BgpAttrs}
    (hb : x.bgp = some attrs) (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) (hproto : x.protocol = .bgp) :
    ∃ pre, Bgp.preExport s x = some pre ∧ pre.communities = x.communities ∧ pre.bgp.isSome ∧
      pre.network = x.network ∧ pre.nextHop = .discard ∧ pre.protocol = .bgp ∧
      pre.nonRouting = false ∧ pre.generated = x.generated ∧
      pre.bgp.map (·.asPath) = some attrs.asPath := by
  cases hp : Bgp.preExport s x with
  | none =>
    exfalso
    simp [Bgp.preExport, hb, hna, hne, hs.ebgp, hs.mode, hproto, Bgp.allowAsPathOut,
      Bgp.preExport.reflectedClusterList, bind, Option.bind, guard, pure, failure] at hp
  | some pre =>
    refine ⟨pre, rfl, ?_⟩
    simp [Bgp.preExport, hb, hna, hne, hs.ebgp, hs.mode, hproto, Bgp.allowAsPathOut,
      Bgp.preExport.reflectedClusterList, bind, Option.bind, guard, pure, failure] at hp
    subst hp
    simp [Route.communities, hb]

theorem postExport_facts (s : Bgp.Session) (hs : SessOk s) (nh : Option Ip) (o : Route)
    (hnh : o.nextHop = .discard) (hp : o.protocol = .bgp) :
    let y := Bgp.postExport s nh o
    y.network = o.network ∧ y.nextHop = .ip s.localIp ∧ y.protocol = .bgp ∧
      y.nonRouting = o.nonRouting ∧ y.generated = o.generated ∧ y.bgp.isSome ∧
      y.asPath = #[AsSet.single s.localAs] ++ o.asPath ∧
      ∀ c, c.isStandard = true → y.communities.contains c = o.communities.contains c := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, by simp [Bgp.postExport], ?_, ?_⟩
  · simp [Bgp.postExport, Route.nextHopIp?, hnh, hs.ebgp]
  · simp [Bgp.postExport, hp]
  · simp [Bgp.postExport, Route.asPath, hs.ebgp]
    cases hb : o.bgp <;> simp [hb]
  · intro c hc
    simp only [Bgp.postExport, Route.communities, hs.comm, hs.ext, hs.ebgp, Option.map_some,
      Option.getD_some, Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false, if_true,
      Bgp.dropNonTransitive, CommunitySet.filter, CommunitySet.contains]
    cases c with
    | standard v =>
      apply Bool.eq_iff_iff.mpr
      simp [Array.contains_iff_mem, Community.isStandard, Community.isTransitive]
      cases hb : o.bgp <;> simp [hb]
    | _ => simp [Community.isStandard] at hc

theorem T_standard : ∀ c ∈ T, c.isStandard = true := by decide

def expRes (k : Configuration) (s : Bgp.Session) (P : List Community) : Option (Bool × List Community) :=
  match k.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some ep => polRes k P ep
  | none => none

def impRes (c : Configuration) (s : Bgp.Session) (P : List Community) : Option (Bool × List Community) :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => some (true, P)
  | some ip => polRes c P ip

/-- No route filter list of the configuration permits the network. -/
def NoPfx (c : Configuration) (n : Prefix) : Prop :=
  ∀ name l, c.routeFilterLists.find? name = some l → false = l.permits n

theorem exportRoute_eq {k : Configuration} {s : Bgp.Session} (hs : SessOk s) {x : Route}
    {attrs : BgpAttrs} (hb : x.bgp = some attrs)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) (hproto : x.protocol = .bgp)
    (hfmt : useOutputAttributesFor k = false) (hpfx : NoPfx k x.network)
    {P Q : List Community} (hP : HasProf P x) {acc : Bool} (he : expRes k s P = some (acc, Q)) :
    ∃ y, Bgp.exportRoute k s x = .ok (if acc then some y else none) ∧
      y.network = x.network ∧ y.nextHop = .ip s.localIp ∧ y.protocol = .bgp ∧
      y.nonRouting = false ∧ y.generated = x.generated ∧ y.bgp.isSome ∧
      y.asPath = #[AsSet.single s.localAs] ++ x.asPath ∧ HasProf Q y := by
  obtain ⟨pre, hpre, hpc, hpb, hpn, hpnh, hpp, hpnr, hpg, hpa⟩ := preExport_eq hs hb hna hne hproto
  unfold expRes at he
  split at he
  · rename_i pol hpol
    obtain ⟨⟨r, es⟩, hp, heq⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have hproc := process_eq (ctx := Bgp.policyContext k s .out x) (o := pre) hp rfl hfmt rfl
      (memOf_sound hP) hpfx
    have hfr := applyAll_frame x es pre
    simp only [frame, Prod.mk.injEq] at hfr
    obtain ⟨hn1, hnh1, hp1, hnr1, hg1, ha1, hb1, hap1⟩ := hfr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      postExport_facts s hs x.nextHopIp? (applyAll x es pre) (hnh1.trans hpnh) (hp1.trans hpp)
    refine ⟨_, ?_, h1.trans (hn1.trans hpn), h2, h3, h4.trans (hnr1.trans hpnr),
      h5.trans (hg1.trans hpg), h6, ?_, ?_⟩
    · unfold Bgp.exportRoute
      simp only [hpre, hpol, hproc, bind, Except.bind, pure, Except.pure]
      cases r.value <;> rfl
    · rw [h7]
      congr 1
      simp only [Route.asPath, hap1, hpa, hb]
      simp
    · intro c hc
      rw [h8 c (T_standard c hc)]
      exact hasProf_applyAll hP hpc hpb es c hc
  · cases he

theorem importRoute_eq {c : Configuration} {s : Bgp.Session} {y : Route} {attrs : BgpAttrs}
    (hb : y.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    {nh : Ip} (hnh : y.nextHopIp? = some nh) (hebgp : s.isEbgp = true)
    (hfmt : useOutputAttributesFor c = false) (hpfx : NoPfx c y.network)
    {P Q : List Community} (hP : HasProf P y) {acc : Bool} (hi : impRes c s P = some (acc, Q)) :
    ∃ z, Bgp.importRoute c s y = .ok (if acc then some z else none) ∧
      z.network = y.network ∧ z.nextHop = .ip nh ∧ z.protocol = .bgp ∧
      z.nonRouting = y.nonRouting ∧ z.generated = y.generated ∧ z.bgp.isSome ∧
      z.asPath = y.asPath ∧ HasProf Q z := by
  let b : Route := { y with
      admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nh
      protocol := if s.isEbgp then .bgp else .ibgp
      bgp := some { attrs with
        receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
        originMechanism := .learned
        receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
  have hbc : b.communities = y.communities := by simp [b, Route.communities, hb]
  unfold impRes at hi
  split at hi
  · rename_i hnone
    simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
    refine ⟨b, ?_, rfl, rfl, by simp [b, hebgp], rfl, rfl, by simp [b], ?_, ?_⟩
    · unfold Bgp.importRoute
      simp only [hb, hloop, hnh, hebgp, hnone]
      simp [b, pure, Except.pure, hebgp]
    · simp [b, Route.asPath, hb]
    · intro c hc; rw [hbc]; exact hP c hc
  · rename_i pol hpol
    obtain ⟨⟨r, es⟩, hp, heq⟩ := Option.map_eq_some_iff.mp hi
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have hproc := process_eq (ctx := Bgp.policyContext c s .in y) (o := b) hp rfl hfmt rfl
      (memOf_sound hP) hpfx
    have hfr := applyAll_frame y es b
    simp only [frame, Prod.mk.injEq] at hfr
    obtain ⟨hn1, hnh1, hp1, hnr1, hg1, ha1, hb1, hap1⟩ := hfr
    refine ⟨applyAll y es b, ?_, hn1, hnh1, hp1.trans (by simp [b, hebgp]), hnr1, hg1, by rw [hb1]; simp [b], ?_, ?_⟩
    · unfold Bgp.importRoute
      simp only [hb, hloop, hnh, hpol, Bool.false_eq_true, if_false]
      erw [hproc]
      cases r.value <;> rfl
    · simp only [Route.asPath, hap1]; simp [b, hb]
    · exact hasProf_applyAll hP hbc (by simp [b]) es

end FatTree.Sol
