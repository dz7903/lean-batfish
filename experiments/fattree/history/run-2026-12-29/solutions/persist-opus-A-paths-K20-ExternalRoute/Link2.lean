import experiments.fattree.runs.trial.Link

/-!
# Crossing a session, abstractly

`linkSafeB`: whatever the guards decide, a route that crosses the session ends with marks
satisfying `Q`. `linkPassB`: every route crosses.
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

/-- What is known of the regexes (`rv`) and of whole AS-path lists (`lt`: the list accepts). -/
structure RV where
  rv : String → List Bool
  lt : AsPathAccessList → Bool

def pgOf (c : Configuration) (rv : RV) (down ext : Bool) : BooleanExpr → List Bool
  | .legacyMatchAsPath name => match c.asPathAccessLists.find? name with
    | some l => if rv.lt l then [true] else plAbs rv.rv l.lines.toList
    | none => []
  | .matchCommunities .input (.reference name) => match cmRef c (memOf down ext) name with
    | some v => [v]
    | none => []
  | .matchPrefixSet (.named name) => match c.routeFilterLists.find? name with
    | some l => if rflOut l then [false] else []
    | none => []
  | _ => []

def RvOk (c : Configuration) (rv : RV) (path : AsPath) : Prop :=
  (∀ name l, c.asPathAccessLists.find? name = some l → ∀ line ∈ l.lines,
    ∃ v ∈ rv.rv line.regex, regexFind line.regex path.render = .ok v) ∧
  (∀ name l, c.asPathAccessLists.find? name = some l → rv.lt l = true → l.permits path = .ok true)

def Flags (r : Route) (down ext : Bool) : Prop :=
  r.communities.contains FatTree.downTag = down ∧ r.communities.contains FatTree.externalTag = ext ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false

theorem memOf_sound (r : Route) (down ext : Bool) (hf : Flags r down ext) :
    ∀ x b, memOf down ext x = some b → r.communities.contains x = b := by
  intro x b h
  unfold memOf at h
  split at h
  · rename_i hx; subst hx; simp at h; rw [← h]; exact hf.1
  · split at h
    · rename_i hx; subst hx; simp at h; rw [← h]; exact hf.2.1
    · split at h
      · rename_i hx; subst hx; simp at h; subst h; exact hf.2.2.1
      · split at h
        · rename_i hx; subst hx; simp at h; subst h; exact hf.2.2.2
        · cases h

theorem pgOf_ok (c : Configuration) (o : Route) (rv : RV) (down ext : Bool)
    (hf : Flags o down ext) (hp : FatTree.External o.network) (hrv : RvOk c rv o.asPath) :
    PGOk (gvReal c o) (pgOf c rv down ext) := by
  constructor
  · intro g b hg hne
    cases g <;> simp only [gvReal, reduceCtorEq] at hg
    case legacyMatchAsPath name =>
      split at hg
      · rename_i l hl
        cases hlt : rv.lt l with
        | true =>
          rw [hrv.2 name l hl hlt] at hg
          simp at hg; subst hg; simp [pgOf, hl, hlt]
        | false =>
          obtain ⟨v, hv, hpe⟩ := plAbs_sound rv.rv l o.asPath (hrv.1 name l hl)
          rw [hpe] at hg
          simp at hg; subst hg; simp [pgOf, hl, hv, hlt]
      · cases hg
    case matchCommunities se me =>
      cases se <;> cases me <;> simp only [reduceCtorEq] at hg
      case input.reference name =>
        cases hc : cmRef c (memOf down ext) name with
        | none => simp [pgOf, hc] at hne
        | some v =>
          have := cmRef_sound c (memOf down ext) o.communities (memOf_sound o down ext hf) name v hc
          rw [this] at hg
          simp at hg; subst hg; simp [pgOf, hc]
    case matchPrefixSet ps =>
      cases ps <;> simp only [reduceCtorEq] at hg
      case named name =>
        simp only [Option.map_eq_some_iff] at hg
        obtain ⟨l, hl, rfl⟩ := hg
        cases hr : rflOut l with
        | false => simp [pgOf, hl, hr] at hne
        | true => simp [pgOf, hl, hr, rflOut_sound l hr o.network hp]
  · intro g hne
    cases g <;> simp only [pgOf, ne_eq, not_true_eq_false] at hne
    case legacyMatchAsPath name =>
      split at hne
      · rename_i l hl
        obtain ⟨v, hv, hpe⟩ := plAbs_sound rv.rv l o.asPath (hrv.1 name l hl)
        exact ⟨v, by simp [gvReal, hl, hpe]⟩
      · simp at hne
    case matchCommunities se me =>
      cases se <;> cases me <;> simp only [reduceCtorEq, not_true_eq_false] at hne
      case input.reference name =>
        cases hc : cmRef c (memOf down ext) name with
        | none => simp [hc] at hne
        | some v =>
          have := cmRef_sound c (memOf down ext) o.communities (memOf_sound o down ext hf) name v hc
          exact ⟨v, by simp [gvReal, this]⟩
    case matchPrefixSet ps =>
      cases ps <;> simp only [reduceCtorEq, not_true_eq_false] at hne
      case named name =>
        split at hne
        · rename_i l hl
          exact ⟨l.permits o.network, by simp [gvReal, hl]⟩
        · simp at hne

/-! ## Pre- and post-export -/

theorem preExport_facts {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.network = r.network ∧ pre.asPath = r.asPath ∧ pre.communities = r.communities ∧
      pre.bgp.isSome = true ∧ pre.nextHop = .discard ∧ pre.generated = r.generated ∧
      pre.nonRouting = false := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    simp only [bind, Option.bind] at h
    repeat' split at h
    all_goals (try simp at h)
    all_goals (try (subst h; simp [Route.asPath, Route.communities, hb]))

theorem postExport_facts (s : Bgp.Session) (nh : Option Ip) (out : Route) (hb : out.bgp.isSome = true)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true) :
    (Bgp.postExport s nh out).network = out.network ∧
    (Bgp.postExport s nh out).asPath = #[AsSet.single s.localAs] ++ out.asPath ∧
    (Bgp.postExport s nh out).bgp.isSome = true ∧
    (Bgp.postExport s nh out).generated = out.generated ∧
    (Bgp.postExport s nh out).nonRouting = out.nonRouting ∧
    (∀ c, c.isStandard = true → c.isTransitive = true →
      (Bgp.postExport s nh out).communities.contains c = out.communities.contains c) ∧
    (Bgp.postExport s nh out).nextHop = (match out.nextHopIp? with
      | some _ => out.nextHop
      | none => .ip s.localIp) := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨rfl, ?_, by simp [Bgp.postExport], rfl, rfl, ?_, ?_⟩
  · simp [Bgp.postExport, Route.asPath, ha, heb]
  · intro c hs ht
    simp only [Bgp.postExport, Route.communities, ha, heb, hsc, Option.getD_some, Option.map_some,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bgp.dropNonTransitive]
    split <;> simp [contains_filter, hs, ht]
  · simp only [Bgp.postExport, heb, ite_true]
    split <;> simp_all

def flagsOf (down ext : Bool) (sets : List Statement) : Bool × Bool :=
  match lastAdd sets with
  | some L => (down || L.contains FatTree.downTag, ext || L.contains FatTree.externalTag)
  | none => (down, ext)

def noBad (sets : List Statement) : Bool :=
  match lastAdd sets with
  | some L => !L.contains Bgp.noExport && !L.contains Bgp.noAdvertise
  | none => true

theorem flags_after (o out out' : Route) (sets : List Statement) (down ext : Bool)
    (heff : SetEff o out out' sets) (hb : out.bgp.isSome = true) (hoc : out.communities = o.communities)
    (hf : Flags o down ext) (hnb : noBad sets = true) :
    Flags out' (flagsOf down ext sets).1 (flagsOf down ext sets).2 := by
  have hc := heff.comms hb
  unfold flagsOf
  unfold noBad at hnb
  obtain ⟨h1, h2, h3, h4⟩ := hf
  cases hl : lastAdd sets with
  | none =>
    simp only [hl] at hc ⊢
    unfold Flags; rw [hc, hoc]; exact ⟨h1, h2, h3, h4⟩
  | some L =>
    simp only [hl, Bool.and_eq_true, Bool.not_eq_true'] at hc hnb ⊢
    unfold Flags; rw [hc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [contains_addComms]
    · rw [h1]
    · rw [h2]
    · rw [h3, hnb.1]; rfl
    · rw [h4, hnb.2]; rfl

theorem std_tags : FatTree.downTag.isStandard = true ∧ FatTree.downTag.isTransitive = true ∧
    FatTree.externalTag.isStandard = true ∧ FatTree.externalTag.isTransitive = true ∧
    Bgp.noExport.isStandard = true ∧ Bgp.noExport.isTransitive = true ∧
    Bgp.noAdvertise.isStandard = true ∧ Bgp.noAdvertise.isTransitive = true := by
  decide

theorem flags_post (s : Bgp.Session) (nh : Option Ip) (out : Route) (hb : out.bgp.isSome = true)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true) (down ext : Bool)
    (hf : Flags out down ext) : Flags (Bgp.postExport s nh out) down ext := by
  have hp := (postExport_facts s nh out hb heb hsc).2.2.2.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := std_tags
  exact ⟨(hp _ a1 a2).trans hf.1, (hp _ a3 a4).trans hf.2.1, (hp _ a5 a6).trans hf.2.2.1,
    (hp _ a7 a8).trans hf.2.2.2⟩

def rmAllPol (pg : BooleanExpr → List Bool) (P : RoutingPolicy) : List (Bool × List Statement) :=
  match P.statements.toList with
  | [s] => rmAll pg 100 s
  | _ => []

def rmDefPol (pg : BooleanExpr → List Bool) (P : RoutingPolicy) : Bool :=
  match P.statements.toList with
  | [s] => rmDef pg 100 s
  | _ => false

theorem rmPol_mem (gv : BooleanExpr → Option Bool) (pg : BooleanExpr → List Bool) (h : PGOk gv pg)
    (P : RoutingPolicy) (hd : rmDefPol pg P = true) :
    ∃ o, rmPol gv P = some o ∧ o ∈ rmAllPol pg P := by
  unfold rmDefPol at hd
  unfold rmPol rmAllPol
  split at hd
  · rename_i s hs
    simp only [hs]
    obtain ⟨o, ho⟩ := rmDef_some gv pg h 100 s hd
    exact ⟨o, ho, rmAll_sound gv pg h 100 s o hd ho⟩
  · cases hd

/-! ## The link check -/

/-- After the export policy's outcome `o`, the import side: every outcome accepted must satisfy
`Q`, and with `pass`, every outcome is accepted. -/
def impSideB (ci : Configuration) (PI : RoutingPolicy) (rvI : RV) (f1 : Bool × Bool)
    (Q : Bool → Bool → Bool) (pass : Bool) : Bool :=
  rmDefPol (pgOf ci rvI f1.1 f1.2) PI &&
  (rmAllPol (pgOf ci rvI f1.1 f1.2) PI).all fun o' =>
    o'.2.all isSetterB && (if pass then o'.1 else true) &&
      (!o'.1 || (noBad o'.2 && Q (flagsOf f1.1 f1.2 o'.2).1 (flagsOf f1.1 f1.2 o'.2).2))

def linkB (ck : Configuration) (s : Bgp.Session) (ci : Configuration) (s' : Bgp.Session)
    (rvE rvI : RV) (down ext : Bool) (Q : Bool → Bool → Bool) (pass : Bool) : Bool :=
  match ck.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => false
  | some W => match wrapRM ck W with
    | none => false
    | some PE => rmDefPol (pgOf ck rvE down ext) PE &&
      match s'.localEnd.af.importPolicy.bind ci.routingPolicies.find? with
      | none => false
      | some PI => (rmAllPol (pgOf ck rvE down ext) PE).all fun o =>
          o.2.all isSetterB && (if pass then o.1 else true) &&
            (!o.1 || (noBad o.2 && impSideB ci PI rvI (flagsOf down ext o.2) Q pass))

/-- The facts about a route that crossed a session. -/
structure Crossed (s : Bgp.Session) (r y : Route) : Prop where
  network : y.network = r.network
  asPath : y.asPath = #[AsSet.single s.localAs] ++ r.asPath
  bgp : y.bgp.isSome = true
  generated : y.generated = r.generated
  nonRouting : y.nonRouting = false
  nextHop : y.nextHop = .ip s.localIp

theorem link_safe (ck ci : Configuration) (s s' : Bgp.Session) (rvE rvI : RV)
    (down ext : Bool) (Q : Bool → Bool → Bool) (pass : Bool)
    (hchk : linkB ck s ci s' rvE rvI down ext Q pass = true)
    (hfk : useOutputAttributesFor ck = false) (hfi : useOutputAttributesFor ci = false)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (r x y : Route) (hrb : r.bgp.isSome = true) (hrf : Flags r down ext)
    (hnet : FatTree.External r.network)
    (hrvE : RvOk ck rvE r.asPath) (hrvI : RvOk ci rvI (#[AsSet.single s.localAs] ++ r.asPath))
    (hex : Bgp.exportRoute ck s r = .ok (some x)) (him : Bgp.importRoute ci s' x = .ok (some y)) :
    Crossed s r y ∧ ∃ d2 e2, Q d2 e2 = true ∧ Flags y d2 e2 := by
  obtain ⟨pre, W, o, hpre, hW, hproc, hacc, hx⟩ := exportRoute_inv hex
  obtain ⟨pn, pa, pc, pb, pnh, pg, pnr⟩ := preExport_facts hpre
  unfold linkB at hchk
  simp only [hW] at hchk
  split at hchk
  · cases hchk
  · rename_i PE hPE
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hdE, hchk⟩ := hchk
    split at hchk
    · cases hchk
    · rename_i PI hPI
      simp only [List.all_eq_true] at hchk
      -- the export policy
      have hpgE := pgOf_ok ck r rvE down ext hrf hnet hrvE
      obtain ⟨⟨accE, se⟩, hse, hmemE⟩ := rmPol_mem _ _ hpgE PE hdE
      have hoE := hchk _ hmemE
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hoE
      obtain ⟨⟨hsetE, _⟩, hrestE⟩ := hoE
      obtain ⟨out1, hout1⟩ := applySets_some r se hsetE pre
      have hpw := process_wrap (Bgp.policyContext ck s .out r) (gvReal ck r) (guards_ok _) hfk rfl W PE hPE
        accE se hse pre out1 hout1
      rw [hproc] at hpw
      cases hpw
      simp only at hacc
      subst hacc
      rcases hrestE with h | ⟨hnbE, himp⟩
      · cases h
      have heff1 := applySets_eff r se pre out1 hout1
      have hf1 := flags_after r pre out1 se down ext heff1 pb pc hrf hnbE
      have hb1 : out1.bgp.isSome = true := heff1.bgp.trans pb
      obtain ⟨xn, xa, xb, xg, xnr, _, xnh⟩ := postExport_facts s r.nextHopIp? out1 hb1 heb hsc
      have hfx := flags_post s r.nextHopIp? out1 hb1 heb hsc _ _ hf1
      rw [← hx] at xn xa xb xg xnr xnh hfx
      -- the import policy
      obtain ⟨attrs, nhip, o2, hxb, hnh, hproc2, hacc2, hy⟩ := importRoute_inv hPI him
      unfold impSideB at himp
      simp only [Bool.and_eq_true, List.all_eq_true] at himp
      obtain ⟨hdI, himp⟩ := himp
      have hxpath : x.asPath = #[AsSet.single s.localAs] ++ r.asPath := by
        rw [xa, heff1.asPath, pa]
      have hxnet : x.network = r.network := by rw [xn, heff1.network, pn]
      have hpgI := pgOf_ok ci x rvI _ _ hfx (by rw [hxnet]; exact hnet) (by rw [hxpath]; exact hrvI)
      obtain ⟨⟨accI, si⟩, hsi, hmemI⟩ := rmPol_mem _ _ hpgI PI hdI
      have hoI := himp _ hmemI
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hoI
      obtain ⟨⟨hsetI, _⟩, hrestI⟩ := hoI
      obtain ⟨out2, hout2⟩ := applySets_some x si (List.all_eq_true.mpr hsetI) (impBase s' x attrs nhip)
      have hpr := process_rm (Bgp.policyContext ci s' .in x) (gvReal ci x) (guards_ok _) hfi rfl PI
        accI si hsi _ out2 hout2
      rw [hproc2] at hpr
      cases hpr
      simp only at hacc2
      subst hacc2
      rcases hrestI with h | ⟨hnbI, hQ⟩
      · cases h
      rw [hy]
      have hbase_b : (impBase s' x attrs nhip).bgp.isSome = true := by simp [impBase]
      have hbase_c : (impBase s' x attrs nhip).communities = x.communities := by
        simp [impBase, Route.communities, hxb]
      have heff2 := applySets_eff x si _ out2 hout2
      have hf2 := flags_after x _ out2 si _ _ heff2 hbase_b hbase_c hfx hnbI
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, _, _, hQ, hf2⟩
      · rw [heff2.network]; exact hxnet
      · rw [heff2.asPath]
        have h1 : (impBase s' x attrs nhip).asPath = attrs.asPath := by simp [impBase, Route.asPath]
        rw [h1, ← hxpath]; simp [Route.asPath, hxb]
      · rw [heff2.bgp]; exact hbase_b
      · rw [heff2.generated]; simp only [impBase]; rw [xg, heff1.generated, pg]
      · rw [heff2.nonRouting]; simp only [impBase]; rw [xnr, heff1.nonRouting, pnr]
      · rw [heff2.nextHop]; simp only [impBase]
        have : out1.nextHopIp? = none := by
          simp [Route.nextHopIp?, heff1.nextHop, pnh]
        rw [this] at xnh
        simp only at xnh
        simp only [Route.nextHopIp?, xnh, Option.some.injEq] at hnh
        rw [hnh]

theorem preExport_some (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) (hb : r.bgp = some attrs)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) (heb : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport
  simp [hb, hna, hne, heb, hmode, Bgp.allowAsPathOut, guard, Bgp.preExport.reflectedClusterList]

theorem link_pass (ck ci : Configuration) (s s' : Bgp.Session) (rvE rvI : RV)
    (down ext : Bool) (Q : Bool → Bool → Bool)
    (hchk : linkB ck s ci s' rvE rvI down ext Q true = true)
    (hfk : useOutputAttributesFor ck = false) (hfi : useOutputAttributesFor ci = false)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (r : Route) (hrb : r.bgp.isSome = true) (hrf : Flags r down ext)
    (hnet : FatTree.External r.network)
    (hrvE : RvOk ck rvE r.asPath) (hrvI : RvOk ci rvI (#[AsSet.single s.localAs] ++ r.asPath))
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s.localAs] ++ r.asPath) s'.localAs = false) :
    ∃ x y, Bgp.exportRoute ck s r = .ok (some x) ∧ Bgp.importRoute ci s' x = .ok (some y) ∧
      Crossed s r y ∧ ∃ d2 e2, Q d2 e2 = true ∧ Flags y d2 e2 := by
  obtain ⟨ra, hra⟩ := Option.isSome_iff_exists.mp hrb
  have hna : ra.communities.contains Bgp.noAdvertise = false := by
    have := hrf.2.2.2; simpa [Route.communities, hra] using this
  have hne : ra.communities.contains Bgp.noExport = false := by
    have := hrf.2.2.1; simpa [Route.communities, hra] using this
  obtain ⟨pre, hpre⟩ := preExport_some s r ra hra hna hne heb hmode
  obtain ⟨pn, pa, pc, pb, pnh, pg, pnr⟩ := preExport_facts hpre
  have hchk0 := hchk
  unfold linkB at hchk
  cases hW : ck.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => rw [hW] at hchk; cases hchk
  | some W =>
    simp only [hW] at hchk
    split at hchk
    · cases hchk
    · rename_i PE hPE
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hdE, hchk⟩ := hchk
      split at hchk
      · cases hchk
      · rename_i PI hPI
        simp only [List.all_eq_true] at hchk
        have hpgE := pgOf_ok ck r rvE down ext hrf hnet hrvE
        obtain ⟨⟨accE, se⟩, hse, hmemE⟩ := rmPol_mem _ _ hpgE PE hdE
        have hoE := hchk _ hmemE
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ite_true] at hoE
        obtain ⟨⟨hsetE, hacc⟩, hrestE⟩ := hoE
        subst hacc
        rcases hrestE with h | ⟨hnbE, himp⟩
        · cases h
        obtain ⟨out1, hout1⟩ := applySets_some r se hsetE pre
        have hpw := process_wrap (Bgp.policyContext ck s .out r) (gvReal ck r) (guards_ok _) hfk rfl W PE
          hPE true se hse pre out1 hout1
        have hex := exportRoute_of hpre hW hpw
        have heff1 := applySets_eff r se pre out1 hout1
        have hf1 := flags_after r pre out1 se down ext heff1 pb pc hrf hnbE
        have hb1 : out1.bgp.isSome = true := heff1.bgp.trans pb
        obtain ⟨xn, xa, xb, xg, xnr, _, xnh⟩ := postExport_facts s r.nextHopIp? out1 hb1 heb hsc
        have hfx := flags_post s r.nextHopIp? out1 hb1 heb hsc _ _ hf1
        generalize hx : Bgp.postExport s r.nextHopIp? out1 = x at xn xa xb xg xnr xnh hfx hex
        obtain ⟨xattrs, hxattrs⟩ := Option.isSome_iff_exists.mp xb
        have hxpath : x.asPath = #[AsSet.single s.localAs] ++ r.asPath := by
          rw [xa, heff1.asPath, pa]
        have hxnet : x.network = r.network := by rw [xn, heff1.network, pn]
        have hnh1 : out1.nextHopIp? = none := by
          simp [Route.nextHopIp?, heff1.nextHop, pnh]
        rw [hnh1] at xnh
        simp only at xnh
        have hxnh : x.nextHopIp? = some s.localIp := by simp [Route.nextHopIp?, xnh]
        unfold impSideB at himp
        simp only [Bool.and_eq_true, List.all_eq_true] at himp
        obtain ⟨hdI, himp⟩ := himp
        have hpgI := pgOf_ok ci x rvI _ _ hfx (by rw [hxnet]; exact hnet) (by rw [hxpath]; exact hrvI)
        obtain ⟨⟨accI, si⟩, hsi, hmemI⟩ := rmPol_mem _ _ hpgI PI hdI
        have hoI := himp _ hmemI
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ite_true] at hoI
        obtain ⟨⟨hsetI, hacc2⟩, _⟩ := hoI
        subst hacc2
        obtain ⟨out2, hout2⟩ := applySets_some x si (List.all_eq_true.mpr hsetI)
          (impBase s' x xattrs s.localIp)
        have hpr := process_rm (Bgp.policyContext ci s' .in x) (gvReal ci x) (guards_ok _) hfi rfl PI
          true si hsi _ out2 hout2
        have hloop' : Bgp.AsPath.containsAs xattrs.asPath s'.localAs = false := by
          have : x.asPath = xattrs.asPath := by simp [Route.asPath, hxattrs]
          rw [← this, hxpath]; exact hloop
        have him := importRoute_of hPI hxattrs hloop' hxnh hpr
        refine ⟨x, out2, hex, him, ?_⟩
        exact link_safe ck ci s s' rvE rvI down ext Q true hchk0 hfk hfi heb hsc r x out2 hrb hrf hnet
          hrvE hrvI hex him

/-! ## Routes from outside -/

def wanB (ci : Configuration) (s' : Bgp.Session) (rvI : RV) (down ext : Bool)
    (Q : Bool → Bool → Bool) (pass : Bool) : Bool :=
  match s'.localEnd.af.importPolicy.bind ci.routingPolicies.find? with
  | none => false
  | some PI => impSideB ci PI rvI (down, ext) Q pass

structure Imported (x y : Route) : Prop where
  network : y.network = x.network
  asPath : y.asPath = x.asPath
  bgp : y.bgp.isSome = true
  generated : y.generated = x.generated
  nonRouting : y.nonRouting = x.nonRouting

theorem wan_import (ci : Configuration) (s' : Bgp.Session) (rvI : RV) (down ext : Bool)
    (Q : Bool → Bool → Bool) (pass : Bool) (hchk : wanB ci s' rvI down ext Q pass = true)
    (hfi : useOutputAttributesFor ci = false)
    (x : Route) (attrs : BgpAttrs) (hxb : x.bgp = some attrs) (nhip : Ip) (hnh : x.nextHopIp? = some nhip)
    (hf : Flags x down ext) (hnet : FatTree.External x.network) (hrvI : RvOk ci rvI x.asPath) :
    (∀ y, Bgp.importRoute ci s' x = .ok (some y) → Imported x y ∧ y.nextHop = .ip nhip ∧
      ∃ d2 e2, Q d2 e2 = true ∧ Flags y d2 e2) ∧
    (pass = true → Bgp.AsPath.containsAs attrs.asPath s'.localAs = false →
      ∃ y, Bgp.importRoute ci s' x = .ok (some y)) := by
  unfold wanB at hchk
  split at hchk
  · cases hchk
  · rename_i PI hPI
    unfold impSideB at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨hdI, himp⟩ := hchk
    have hpgI := pgOf_ok ci x rvI _ _ hf hnet hrvI
    obtain ⟨⟨accI, si⟩, hsi, hmemI⟩ := rmPol_mem _ _ hpgI PI hdI
    have hoI := himp _ hmemI
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hoI
    obtain ⟨⟨hsetI, hpassI⟩, hrestI⟩ := hoI
    obtain ⟨out2, hout2⟩ := applySets_some x si (List.all_eq_true.mpr hsetI) (impBase s' x attrs nhip)
    have hpr := process_rm (Bgp.policyContext ci s' .in x) (gvReal ci x) (guards_ok _) hfi rfl PI
      accI si hsi _ out2 hout2
    have hbase_b : (impBase s' x attrs nhip).bgp.isSome = true := by simp [impBase]
    have hbase_c : (impBase s' x attrs nhip).communities = x.communities := by
      simp [impBase, Route.communities, hxb]
    have heff2 := applySets_eff x si _ out2 hout2
    refine ⟨?_, ?_⟩
    · intro y him
      obtain ⟨attrs', nhip', o2, hxb', hnh', hproc2, hacc2, hy⟩ := importRoute_inv hPI him
      rw [hxb] at hxb'; cases hxb'
      rw [hnh] at hnh'; cases hnh'
      rw [hpr] at hproc2
      cases hproc2
      simp only at hacc2
      subst hacc2
      rcases hrestI with h | ⟨hnbI, hQ⟩
      · cases h
      rw [hy]
      have hf2 := flags_after x _ out2 si _ _ heff2 hbase_b hbase_c hf hnbI
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, _, _, hQ, hf2⟩
      · rw [heff2.network]; rfl
      · rw [heff2.asPath]; simp [impBase, Route.asPath, hxb]
      · rw [heff2.bgp]; exact hbase_b
      · rw [heff2.generated]; rfl
      · rw [heff2.nonRouting]; rfl
      · rw [heff2.nextHop]; rfl
    · intro hp hloop
      subst hp
      simp only [ite_true] at hpassI
      subst hpassI
      exact ⟨out2, importRoute_of hPI hxb hloop hnh hpr⟩

end FT
