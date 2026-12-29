import experiments.fattree.runs.trial.Frame

/-! # P1: a link keeps the invariant -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

def RM.guards : RM → List Guard
  | .permit _ => []
  | .deny g rest => g :: rest.guards
  | .permitIf g _ => [g]

def RM.accSets : RM → List (List SetSt)
  | .permit sets => [sets]
  | .deny _ rest => rest.accSets
  | .permitIf _ sets => [sets]

theorem accSets_of_run {c : Configuration} {r : Route} :
    ∀ {rm : RM} {sets : List SetSt}, rm.Run c r (some sets) → sets ∈ rm.accSets := by
  intro rm
  induction rm with
  | permit s => intro sets h; simp only [RM.Run, Option.some.injEq] at h; subst h; simp [RM.accSets]
  | deny g rest ih =>
    intro sets h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact ih h
  | permitIf g s =>
    intro sets h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · simp only [Option.some.injEq] at h; subst h; simp [RM.accSets]
    · cases h

/-- A guard whose value can be computed on the routes of the fabric. -/
def guardOkB (c : Configuration) : Guard → Bool
  | .asPath n => match c.asPathAccessLists.find? n with
    | some l => l.lines.all fun ln => ln.regex == ".*" || filterTable.any (·.1 == ln.regex)
    | none => false
  | .comm n => match c.communitySetMatchExprs.find? n with
    | some (.hasCommunity (.is _)) => true
    | _ => false
  | .pfx n => (c.routeFilterLists.find? n).isSome

theorem regex_val {re : String} (h : (re == ".*" || filterTable.any (·.1 == re)) = true)
    {F asns : List Nat} (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) :
    ∃ b, regexFind re (pathOf F asns).render = .ok b := by
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨⟨re', u⟩, hm, hre⟩
  · exact ⟨true, dotstar _⟩
  · simp only at hre; subst hre
    obtain ⟨b, hb, _⟩ := filter_sound hm hF hw
    exact ⟨b, hb⟩

theorem guard_val {c : Configuration} {g : Guard} (hg : guardOkB c g = true) {r : Route}
    {F asns : List Nat} (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns)
    (hp : r.asPath = pathOf F asns) : ∃ b, g.Val c r b := by
  cases g with
  | asPath n =>
    simp only [guardOkB] at hg
    split at hg
    · rename_i l hl
      simp only [Array.all_eq_true'] at hg
      have hv : ∀ ln ∈ l.lines, ∃ b, regexFind ln.regex r.asPath.render = .ok b := fun ln hln => by
        rw [hp]; exact regex_val (hg ln hln) hF hw
      classical
      let f : AsPathAccessListLine → Bool := fun ln =>
        if h : ln ∈ l.lines then Classical.choose (hv ln h) else false
      refine ⟨_, l, hl, permits_eq l r.asPath f fun ln hln => ?_⟩
      simp only [f, hln, dite_true]
      exact Classical.choose_spec (hv ln hln)
    · cases hg
  | comm n =>
    simp only [guardOkB] at hg
    split at hg
    · rename_i x c' hx
      exact ⟨_, _, hx, eval_has _ 253 c' _⟩
    · cases hg
  | pfx n =>
    simp only [guardOkB] at hg
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hg
    exact ⟨_, l, hl, rfl⟩

theorem run_exists {c : Configuration} {r : Route} {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) (hp : r.asPath = pathOf F asns) :
    ∀ (rm : RM), rm.guards.all (guardOkB c) = true → ∃ o, rm.Run c r o := by
  intro rm
  induction rm with
  | permit sets => intro _; exact ⟨_, rfl⟩
  | deny g rest ih =>
    intro h
    simp only [RM.guards, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := guard_val h.1 hF hw hp
    cases b
    · obtain ⟨o, ho⟩ := ih h.2; exact ⟨o, Or.inr ⟨hb, ho⟩⟩
    · exact ⟨none, Or.inl ⟨hb, rfl⟩⟩
  | permitIf g sets =>
    intro h
    simp only [RM.guards, List.all_cons, List.all_nil, Bool.and_true] at h
    obtain ⟨b, hb⟩ := guard_val h hF hw hp
    cases b
    · exact ⟨none, Or.inr ⟨hb, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨hb, rfl⟩⟩


theorem val_det {c : Configuration} {r : Route} {g : Guard} (h1 : g.Val c r true)
    (h2 : g.Val c r false) : False := by
  cases g with
  | asPath n =>
    obtain ⟨l, hl, hp⟩ := h1; obtain ⟨l', hl', hp'⟩ := h2
    rw [hl] at hl'; cases hl'; rw [hp] at hp'; cases hp'
  | comm n =>
    obtain ⟨l, hl, hp⟩ := h1; obtain ⟨l', hl', hp'⟩ := h2
    rw [hl] at hl'; cases hl'; rw [hp] at hp'; cases hp'
  | pfx n =>
    obtain ⟨l, hl, hp⟩ := h1; obtain ⟨l', hl', hp'⟩ := h2
    rw [hl] at hl'; cases hl'; rw [hp] at hp'; cases hp'

def wrapRM (c : Configuration) (pol : Option RoutingPolicy) : Option RM :=
  match pol with
  | some p => match p.statements.toList with
    | [.ifThen (.conjunction cs) ts fs] =>
      match cs.toList, ts.toList, fs.toList with
      | [.call cn, .call xn], [.static .exitAccept], [.static .exitReject] =>
        match c.routingPolicies.find? cn with
        | some cp => match cp.statements.toList with
          | [.static .returnTrue] => match c.routingPolicies.find? xn with
            | some xp => match xp.statements.toList with
              | [s] => match toRM 20 s with
                | some rm => if rm.depth ≤ 100 then some rm else none
                | none => none
              | _ => none
            | none => none
          | _ => none
        | none => none
      | _, _, _ => none
    | _ => none
  | none => none

theorem wrapRM_sound {c : Configuration} {pol : Option RoutingPolicy} {rm : RM}
    (h : wrapRM c pol = some rm) :
    ∃ wn cn xn cn' xn', pol = some ⟨wn, #[wrapStmt cn xn]⟩ ∧
      c.routingPolicies.find? cn = some ⟨cn', #[.static .returnTrue]⟩ ∧
      c.routingPolicies.find? xn = some ⟨xn', #[rm.stmt]⟩ ∧ rm.depth ≤ 100 := by
  unfold wrapRM at h
  split at h <;> try cases h
  rename_i p
  split at h <;> try cases h
  rename_i cs ts fs hst
  split at h <;> try cases h
  rename_i cn xn hcs hts hfs
  split at h <;> try cases h
  rename_i cp hcp
  split at h <;> try cases h
  rename_i hcps
  split at h <;> try cases h
  rename_i xp hxp
  split at h <;> try cases h
  rename_i s hs
  split at h <;> try cases h
  rename_i rm' hrm
  split at h <;> try cases h
  rename_i hd
  refine ⟨p.name, cn, xn, cp.name, xp.name, ?_, ?_, ?_, hd⟩
  · rw [show p = ⟨p.name, p.statements⟩ from rfl, arr_of_toList hst,
      arr_of_toList hcs, arr_of_toList hts, arr_of_toList hfs]; rfl
  · rw [hcp, show cp = ⟨cp.name, cp.statements⟩ from rfl, arr_of_toList hcps]
  · rw [hxp, show xp = ⟨xp.name, xp.statements⟩ from rfl, arr_of_toList hs, toRM_sound 20 hrm]

def importRM (pol : Option RoutingPolicy) : Option RM :=
  match pol with
  | some p => match p.statements.toList with
    | [s] => match toRM 20 s with
      | some rm => if rm.depth ≤ 100 then some rm else none
      | none => none
    | _ => none
  | none => none

theorem importRM_sound {pol : Option RoutingPolicy} {rm : RM} (h : importRM pol = some rm) :
    ∃ n, pol = some ⟨n, #[rm.stmt]⟩ ∧ rm.depth ≤ 100 := by
  unfold importRM at h
  split at h <;> try cases h
  rename_i p
  split at h <;> try cases h
  rename_i s hs
  split at h <;> try cases h
  rename_i rm' hrm
  split at h <;> try cases h
  rename_i hd
  exact ⟨p.name, by rw [← toRM_sound 20 hrm, ← arr_of_toList hs], hd⟩

theorem postExport_comms (s : Bgp.Session) (nh : Option Ip) (x : Route) (he : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (hse : s.localEnd.af.capabilities.sendExtendedCommunity = false) (y : Community) :
    y ∈ (Bgp.postExport s nh x).communities.toArray ↔
      y ∈ x.communities.toArray ∧ y.isStandard = true ∧ y.isTransitive = true := by
  simp [Bgp.postExport, he, hsc, hse, Route.communities, CommunitySet.filter,
    Bgp.dropNonTransitive, Array.mem_filter]
  cases x.bgp <;> simp [and_comm]


def downDenyB (c : Configuration) : RM → Bool
  | .deny (.comm n) _ => n == "DOWN" && (match c.communitySetMatchExprs.find? n with
      | some (.hasCommunity (.is d)) => d == downTag
      | _ => false)
  | _ => false

def cleanB (rm : RM) : Bool := rm.accSets.all fun sets => match lastComm sets with
  | some cs => !cs.contains Bgp.noExport && !cs.contains Bgp.noAdvertise
  | none => true

def downB (rm : RM) : Bool := rm.accSets.all fun sets => match lastComm sets with
  | some cs => cs.contains downTag
  | none => false

def linkFitB (i : Fin network.size) (l : BgpLink) : Bool :=
  if hs : l.sender < network.size then
  match network.routers[l.sender]? with
  | some k =>
    !useOutputAttributesFor k.config && !useOutputAttributesFor network.routers[i].config &&
    l.session.reverse.isEbgp &&
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    l.session.reverse.localEnd.af.capabilities.sendCommunity &&
    !l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity &&
    (match wrapRM k.config (k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy) with
     | some rm => rm.guards.all (guardOkB k.config) &&
        ((!decide (8 ≤ l.sender ∧ l.sender < 12) && downDenyB k.config rm) ||
         (match importRM (l.session.localEnd.af.importPolicy.bind
              network.routers[i].config.routingPolicies.find?) with
          | some rm' => rm'.guards.all (guardOkB network.routers[i].config) &&
              fabricAses.contains l.session.reverse.localAs &&
              (upAses i).contains l.session.reverse.localAs &&
              (upAses ⟨l.sender, hs⟩).all (upAses i).contains &&
              cleanB rm && cleanB rm' && (!decide (8 ≤ l.sender ∧ l.sender < 12) || downB rm)
          | none => false))
     | none => false)
  | none => false
  else false

theorem linkCheck : (List.finRange network.size).all
    (fun i => network.routers[i].bgpLinks.all (linkFitB i)) = true := by native_decide


theorem comms_sub (r out : Route) (sets : List SetSt) (hb : out.bgp.isSome = true) (c : Community)
    (h : c ∈ (outR r sets out).communities.toArray) :
    c ∈ out.communities.toArray ∨ c ∈ r.communities.toArray ∨
      ∃ cs, lastComm sets = some cs ∧ c ∈ cs := by
  rw [outR_comms r sets out hb] at h
  split at h
  · rename_i cs hcs
    rcases (mem_unionComms r cs c).mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨cs, hcs, h⟩)
  · exact Or.inl h

theorem comms_sup (r out : Route) (sets : List SetSt) (hb : out.bgp.isSome = true)
    (heq : out.communities = r.communities) (c : Community) (h : c ∈ r.communities.toArray) :
    c ∈ (outR r sets out).communities.toArray := by
  rw [outR_comms r sets out hb]
  split
  · exact (mem_unionComms r _ c).mpr (Or.inl h)
  · rw [heq]; exact h

theorem comms_last (r out : Route) (sets : List SetSt) (hb : out.bgp.isSome = true)
    {cs : Array Community} (hcs : lastComm sets = some cs) (c : Community) (h : c ∈ cs) :
    c ∈ (outR r sets out).communities.toArray := by
  rw [outR_comms r sets out hb, hcs]
  exact (mem_unionComms r _ c).mpr (Or.inr h)

theorem importBase_comms (s : Bgp.Session) (y : Route) (attrs : BgpAttrs) (nh : Ip)
    (hb : y.bgp = some attrs) : (importBase s y attrs nh).communities = y.communities := by
  simp [importBase, Route.communities, hb]

theorem export_none {c : Configuration} {s : Bgp.Session} {x : Route}
    (h : Bgp.preExport s x = none) : Bgp.exportRoute c s x = .ok none := by
  unfold Bgp.exportRoute; simp [h, pure, Except.pure]

theorem import_loop {c : Configuration} {s : Bgp.Session} {y : Route} {attrs : BgpAttrs}
    (hb : y.bgp = some attrs) (h : Bgp.AsPath.containsAs attrs.asPath s.localAs = true) :
    Bgp.importRoute c s y = .ok none := by
  unfold Bgp.importRoute; simp [hb, h, pure, Except.pure]


theorem class_prepend2 {t : Nat} {r e : Route} {a : Nat} (ha : a ∈ fabricAses) {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) (hr : r.asPath = pathOf F asns)
    (he : e.asPath = pathOf (a :: F) asns) (hc : OfClass t r) : OfClass t e := by
  intro u h1 h8
  unfold InClass
  rw [he, class_prepend u ha hF hw, ← hr]
  exact hc u h1 h8

theorem link_fits' {t : Nat} (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) (hs : l.sender < network.size) {k : Router}
    (hk : network.routers[l.sender]? = some k)
    {x y z : Route} (hx : U t ⟨l.sender, hs⟩ x)
    (hy : Bgp.exportRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute network.routers[i].config l.session y = .ok (some z)) : U t i z := by
  have hc : linkFitB i l = true := by
    have h := linkCheck
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Array.all_eq_true'] at h
    exact h i l hl
  unfold linkFitB at hc
  simp only [hs, dite_true, hk] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hfk, hfi⟩, hre⟩, hmode⟩, hsc⟩, hse⟩, hc⟩ := hc
  obtain ⟨⟨hext, hcls⟩, ⟨F, asns, hpath, hF, hw⟩, hbgp, hnr, hnoexp, hnoadv, hdown⟩ := hx
  have hFf : ∀ b ∈ F, b ∈ fabricAses := fun b hb => upAses_fabric _ b (hF b hb)
  obtain ⟨attrs, hb⟩ : ∃ attrs, x.bgp = some attrs := by
    unfold Route.isBgpRoute at hbgp
    simp only [Bool.and_eq_true] at hbgp
    exact Option.isSome_iff_exists.mp hbgp.1
  have hgen : x.generated = false := by
    unfold Route.isBgpRoute at hbgp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbgp; exact hbgp.2
  have hcomm : communitiesOf x = attrs.communities := by simp [communitiesOf, hb]
  obtain ⟨pre, hpre, hpnh, hpas, hpcm, hpnr, hpgen, hpbgp⟩ := preExport_some
    (s := l.session.reverse) hb (hcomm ▸ hnoadv) (hcomm ▸ hnoexp) hre hmode
  split at hc
  rotate_left
  · cases hc
  rename_i rm hrm
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hgk, hc⟩ := hc
  obtain ⟨wn, cn, xn, cn', xn', hpol, hcp, hxp, hd⟩ := wrapRM_sound hrm
  obtain ⟨o, hrun⟩ := run_exists hFf hw hpath rm hgk
  rw [export_eq hfk hpol hcp hxp hrun hd hpre] at hy
  cases o with
  | none => simp at hy
  | some sets =>
  simp only [Option.isSome_some, ite_true, Except.ok.injEq, Option.some.injEq] at hy
  subst hy
  rcases hc with ⟨hnc, hdd⟩ | hc
  · -- an upward link: the sender's routes carry 65000:1, which the export refuses
    exfalso
    have hnc : ¬ isCore ⟨l.sender, hs⟩ := by
      simp only [isCore]; simp at hnc; omega
    unfold downDenyB at hdd
    split at hdd
    · rename_i n rest
      simp only [Bool.and_eq_true, beq_iff_eq] at hdd
      obtain ⟨rfl, hdd⟩ := hdd
      split at hdd
      · rename_i e d he
        simp only [beq_iff_eq] at hdd; subst hdd
        have hval : (Guard.comm "DOWN").Val k.config x true := by
          refine ⟨_, he, ?_⟩
          rw [eval_has _ 253]
          have := hdown hnc
          rw [hcomm] at this
          simp only [Route.communities, hb, Option.map_some, Option.getD_some]
          exact congrArg Except.ok this
        rcases hrun with ⟨_, h⟩ | ⟨hv, _⟩
        · cases h
        · exact val_det hval hv
      · cases hdd
    · cases hdd
  · split at hc
    rotate_left
    · cases hc
    rename_i rm' hrm'
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true,
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨⟨⟨⟨⟨hgi, hfab⟩, hupi⟩, hupk⟩, hcl⟩, hcl'⟩, hdb⟩ := hc
    obtain ⟨n, hpol', hd'⟩ := importRM_sound hrm'
    have hfr := outR_frame x sets pre
    have hnh0 : (outRoute x pre (some sets)).nextHopIp? = none := by
      simp only [outRoute, Route.nextHopIp?, hfr.1, hpnh]
    obtain ⟨henh, heas, hebgp, henr, hegen, _⟩ :=
      postExport_facts l.session.reverse x.nextHopIp? _ hnh0 hre
    have hepath : (Bgp.postExport l.session.reverse x.nextHopIp? (outRoute x pre (some sets))).asPath
        = pathOf (l.session.reverse.localAs :: F) asns := by
      rw [heas]; simp only [outRoute]; rw [hfr.2.2.1, hpas, hpath]; exact pathOf_cons _ _ _
    generalize hYdef : Bgp.postExport l.session.reverse x.nextHopIp? (outRoute x pre (some sets)) = Y
      at henh heas hebgp henr hegen hepath hz
    obtain ⟨attrsy, hby⟩ := Option.isSome_iff_exists.mp hebgp
    have hYcls : OfClass t Y := class_prepend2 hfab hFf hw hpath hepath hcls
    have hFY : ∀ b ∈ l.session.reverse.localAs :: F, b ∈ fabricAses := fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hfab
      · exact hFf b hb
    obtain ⟨o', hrun'⟩ := run_exists hFY hw hepath rm' (List.all_eq_true.mpr hgi)
    cases hloop : Bgp.AsPath.containsAs attrsy.asPath l.session.localAs with
    | true => rw [import_loop hby hloop] at hz; cases hz
    | false =>
    have hnhY : Y.nextHopIp? = some l.session.reverse.localIp := by
      simp only [Route.nextHopIp?, henh]
    rw [import_eq hfi hby hloop hnhY hpol' hrun' hd'] at hz
    cases o' with
    | none => simp at hz
    | some sets' =>
    simp only [Option.isSome_some, ite_true, Except.ok.injEq, Option.some.injEq, outRoute] at hz
    subst hz
    have hYc : ∀ c, c ∈ Y.communities.toArray ↔
        c ∈ (outR x sets pre).communities.toArray ∧ c.isStandard = true ∧ c.isTransitive = true := by
      intro c; rw [← hYdef]; exact postExport_comms _ _ _ hre hsc hse c
    have hbase : (importBase l.session Y attrsy l.session.reverse.localIp).communities = Y.communities :=
      importBase_comms _ _ _ _ hby
    have hbb : (importBase l.session Y attrsy l.session.reverse.localIp).bgp.isSome = true := rfl
    have hpre_c : pre.communities = x.communities := hpcm
    have hxc : ∀ c, c ∈ x.communities.toArray → c.isStandard = true → c.isTransitive = true →
        c ∈ (communitiesOf (outR Y sets' (importBase l.session Y attrsy l.session.reverse.localIp))).toArray := by
      intro c hc hst htr
      have h1 := comms_sup x pre sets hpbgp hpre_c c hc
      have h2 := (hYc c).mpr ⟨h1, hst, htr⟩
      exact comms_sup Y _ sets' hbb hbase c h2
    have hsub : ∀ c, c ∈ (communitiesOf (outR Y sets' (importBase l.session Y attrsy l.session.reverse.localIp))).toArray →
        c ∈ x.communities.toArray ∨ (∃ cs, lastComm sets = some cs ∧ c ∈ cs) ∨
          (∃ cs, lastComm sets' = some cs ∧ c ∈ cs) := by
      intro c hc
      have hY : c ∈ Y.communities.toArray → (c ∈ x.communities.toArray ∨
          (∃ cs, lastComm sets = some cs ∧ c ∈ cs) ∨ (∃ cs, lastComm sets' = some cs ∧ c ∈ cs)) :=
        fun h => by
        have h1 := ((hYc c).mp h).1
        rcases comms_sub x pre sets hpbgp c h1 with h | h | h
        · rw [hpre_c] at h; exact Or.inl h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      rcases comms_sub Y _ sets' hbb c hc with h | h | h
      · rw [hbase] at h; exact hY h
      · exact hY h
      · exact Or.inr (Or.inr h)
    have hsets := accSets_of_run hrun
    have hsets' := accSets_of_run hrun'
    have hclean : ∀ c, (c = Bgp.noExport ∨ c = Bgp.noAdvertise) →
        (communitiesOf (outR Y sets' (importBase l.session Y attrsy l.session.reverse.localIp))).contains c = false := by
      intro c hcase
      cases h : (communitiesOf (outR Y sets' (importBase l.session Y attrsy l.session.reverse.localIp))).contains c
      · rfl
      · exfalso
        rw [contains_iff] at h
        rcases hsub c h with h | ⟨cs, hcs, h⟩ | ⟨cs, hcs, h⟩
        · rcases hcase with rfl | rfl
          · have := hnoexp; rw [hcomm] at this
            simp only [Route.communities, hb, Option.map_some, Option.getD_some] at h
            rw [← contains_iff] at h; rw [h] at this; cases this
          · have := hnoadv; rw [hcomm] at this
            simp only [Route.communities, hb, Option.map_some, Option.getD_some] at h
            rw [← contains_iff] at h; rw [h] at this; cases this
        · have := List.all_eq_true.mp hcl sets hsets; rw [hcs] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          rcases hcase with rfl | rfl
          · rw [Array.contains_iff_mem.mpr h] at this; cases this.1
          · rw [Array.contains_iff_mem.mpr h] at this; cases this.2
        · have := List.all_eq_true.mp hcl' sets' hsets'; rw [hcs] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          rcases hcase with rfl | rfl
          · rw [Array.contains_iff_mem.mpr h] at this; cases this.1
          · rw [Array.contains_iff_mem.mpr h] at this; cases this.2
    have hfr' := outR_frame Y sets' (importBase l.session Y attrsy l.session.reverse.localIp)
    have hzas : (outR Y sets' (importBase l.session Y attrsy l.session.reverse.localIp)).asPath = Y.asPath := by
      rw [hfr'.2.2.1]; simp [importBase, Route.asPath, hby]
    have hxcomm : x.communities = communitiesOf x := rfl
    refine ⟨⟨?_, ?_⟩, ⟨l.session.reverse.localAs :: F, asns, ?_, ?_, hw⟩, ?_, ?_,
      hclean _ (Or.inl rfl), hclean _ (Or.inr rfl), ?_⟩
    · rw [contains_iff]
      exact hxc _ (by rw [hxcomm, ← contains_iff]; exact hext) rfl rfl
    · intro u h1 h8; unfold InClass; rw [hzas]; exact hYcls u h1 h8
    · rw [hzas]; exact hepath
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hupi
      · exact hupk a (hF a ha)
    · unfold Route.isBgpRoute
      rw [hfr'.2.2.2.2.2, hfr'.2.2.2.2.1]
      simp only [importBase, Option.isSome_some, Bool.true_and, Bool.not_eq_true']
      show Y.generated = false
      rw [hegen]; simp only [outRoute]; rw [hfr.2.2.2.2.1, hpgen, hgen]
    · rw [hfr'.2.2.2.1]
      show Y.nonRouting = false
      rw [henr]; simp only [outRoute]; rw [hfr.2.2.2.1, hpnr]
    · intro _
      rw [contains_iff]
      by_cases hkc : 8 ≤ l.sender ∧ l.sender < 12
      · have hdb' : downB rm = true := by
          rcases hdb with h | h
          · simp [hkc] at h
          · exact h
        unfold downB at hdb'
        have := List.all_eq_true.mp hdb' sets hsets
        split at this
        · rename_i cs hcs
          have h1 := comms_last x pre sets hpbgp hcs downTag (Array.contains_iff_mem.mp this)
          have h2 := (hYc downTag).mpr ⟨h1, rfl, rfl⟩
          exact comms_sup Y _ sets' hbb hbase _ h2
        · cases this
      · have := hdown (by simpa [isCore] using hkc)
        exact hxc _ (by rw [hxcomm, ← contains_iff]; exact this) rfl rfl

end FatTree.Paths.K4.Trial
