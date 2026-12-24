import experiments.fattree.runs.trial.Paths

/-! The safety invariant: what a router's dst routes look like at any time. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The invariant of router `v`. -/
def Inv (N : Network) (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgpBest, r.network = FatTree.dst → rinvB (D N v) r = true) ∧
  (∀ r ∈ x.main, r.network = FatTree.dst → r ∈ x.bgpBest ∨ r ∈ N.routers[v].base)

theorem rinv_parts {d : Nat} {r : Route} (h : rinvB d r = true) :
    r.bgp.isSome = true ∧ r.generated = false ∧ r.communities = {} ∧ pathOkB d r.asPath = true := by
  simp only [rinvB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem rinv_of {d : Nat} {r : Route} (h1 : r.bgp.isSome = true) (h2 : r.generated = false)
    (h3 : r.communities = {}) (h4 : pathOkB d r.asPath = true) : rinvB d r = true := by
  simp [rinvB, h1, h2, h3, h4]

structure RouterFacts (N : Network) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ann : r.announcements = #[]
  condStat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ext : r.externalPeers = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  aggMain : r.config.generateBgpAggregatesFromMainRib = false
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks, linkOkB N i r l = true
  base : ∀ b ∈ r.base, b.network = FatTree.dst → D N i = 0
  orig : origOkB N i r = true
  d0 : D N i = 0 ↔ i = 300

theorem routerFacts {N : Network} {i : Nat} {r : Router} (h : routerOkB N i r = true) :
    RouterFacts N i r := by
  simp only [routerOkB, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h12, ?_, h14, ?_⟩
  · split at h11
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h11
      exact ⟨p, hp, h11.1, h11.2⟩
    · cases h11
  · intro b hb hbd
    have := h13 b hb
    simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hbd h
    · exact h
  · constructor
    · intro h0; have := congrArg (· = true) h15; simp [h0] at this; exact this
    · intro h0; subst h0; have := congrArg (· = true) h15; simpa using this

structure SendFacts (N : Network) (k : Router) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  noAdd : s.additionalPaths = false
  exportId : exportIdB k s = true
  mode : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  sc : s.localEnd.af.capabilities.sendCommunity = false
  sec : s.localEnd.af.capabilities.sendExtendedCommunity = false
  gen : s.localEnd.peer.generatedRoutes = #[]
  das : dA s.localAs = D N k.index

theorem sendFacts {N : Network} {k : Router} {s : Bgp.Session} (h : sendOkB N k s = true) :
    SendFacts N k s := by
  simp only [sendOkB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

structure LinkFacts (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  sidx : (N.routers[l.sender]'lt).index = l.sender
  send : SendFacts N (N.routers[l.sender]'lt) l.session.reverse
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  das : dA l.session.localAs = D N i
  dle : D N i ≤ D N l.sender + 1
  d0s : D N l.sender = 0 ↔ l.session.remoteAs = e00As
  d0 : l.session.localAs = e00As ↔ D N i = 0
  conn : ∃ b ∈ r.base, b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
    b.nonRouting = false ∧ b.nonForwarding = false ∧ b.admin = 0 ∧ b.metric = 0
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

theorem linkFacts {N : Network} {i : Nat} {r : Router} {l : BgpLink} (h : linkOkB N i r l = true) :
    LinkFacts N i r l := by
  unfold linkOkB at h
  cases hk : N.routers[l.sender]? with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    have hlt : l.sender < N.size := by
      rcases Nat.lt_or_ge l.sender N.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
    have hk' : N.routers[l.sender]'hlt = k := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, decide_eq_true_eq,
      Array.any_eq_true, Array.all_eq_true', Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    refine ⟨hlt, by rw [hk']; exact h1, by rw [hk']; exact sendFacts h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩
    · have := congrArg (· = true) h7; simpa using this
    · have := congrArg (· = true) h8; simpa using this
    · obtain ⟨j, hj, hb⟩ := h9
      exact ⟨_, Array.getElem_mem hj, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
    · intro l' hl' heq
      have := h10 l' hl'
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rcases this with h | h
      · exact absurd heq h
      · exact h

theorem facts {N : Network} (hN : allOkB N = true) (v : Fin N.size) :
    RouterFacts N v.val N.routers[v] := routerFacts (routerOk hN v)


theorem base_facts {N : Network} (hN : allOkB N = true) (v : Fin N.size) {b : Route}
    (hb : b ∈ N.routers[v].base) : b.generated = false ∧ b.bgp = none := by
  have h := (facts hN v).orig
  simp only [origOkB, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.1 b hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at this
  exact this

theorem preExport_bgp {s : Bgp.Session} {r : Route} (h : r.bgp = none) : Bgp.preExport s r = none := by
  unfold Bgp.preExport; simp [h, bind, Option.bind]

/-- **What a router sends for dst.** Every dst route router `k` sends over a session that passes
`sendOkB` is the sender's AS prepended to a good path of `k`, of length `D k` when `k` selects only
dst routes of that length. -/
theorem exports_dst {N : Network} (hN : allOkB N = true) (k : Fin N.size) {ks : RouterState}
    (hinv : Inv N k ks) {s : Bgp.Session} (hs : SendFacts N N.routers[k] s)
    {xs : Array Route} (hx : N.routers[k].exports ks s = .ok xs) {y : Route} (hy : y ∈ xs)
    (hyd : y.network = FatTree.dst) :
    ∃ q, y.asPath = #[AsSet.single s.localAs] ++ q ∧ pathOkB (D N k) q = true ∧
      y.communities = {} ∧ y.generated = false ∧ y.nonRouting = false ∧ y.bgp.isSome = true ∧
      y.nextHop = .ip s.localIp ∧
      ((∀ r ∈ ks.bgpBest, r.network = FatTree.dst → r.asPath.size = D N k) → q.size = D N k) ∧
      y.bgp.map (·.weight) = some 0 ∧ y.bgp.map (·.localPreference) = some 100 := by
  have sf := hs
  have hbest : Every (Fits (fun n => n == FatTree.dst) (ks.bgpBest ++ ks.main)) ks.bgpBest :=
    fun r hr _ => Array.mem_append_left _ hr
  have hmain : Every (Fits (fun n => n == FatTree.dst) (ks.bgpBest ++ ks.main)) ks.main :=
    fun r hr _ => Array.mem_append_right _ hr
  obtain ⟨x, hxU, hxb, hcase⟩ := exports_inBlock (block := fun n => n == FatTree.dst) hx hbest hmain
    sf.noAdd (by intro g hg; rw [sf.gen] at hg; simp at hg) hy (by simp [InBlock, hyd])
  have hxd : x.network = FatTree.dst := by simpa [InBlock] using hxb
  -- `x` is a selected route, or a route of the base
  have hx' : x ∈ ks.bgpBest ∨ x ∈ N.routers[k].base := by
    rcases Array.mem_append.mp hxU with h | h
    · exact Or.inl h
    · exact hinv.2 x h hxd
  rcases hcase with he | ⟨hnb, he⟩
  · rw [export_eq sf.exportId] at he
    simp only [Except.ok.injEq] at he
    cases hp : Bgp.preExport s x with
    | none => rw [hp] at he; cases he
    | some pre =>
      rw [hp] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      obtain ⟨hxbgp, _, hnh, hgen, hpath, hnr⟩ := preExport_spec hp
      rcases hx' with hxb' | hxb'
      · obtain ⟨_, hg, hc, hpo⟩ := rinv_parts (hinv.1 x hxb' hxd)
        obtain ⟨_, ha, hco, hb, hge, hnr', hnh', _, hw, hlp, _⟩ := postExport_spec (nh := x.nextHopIp?) (pre := pre)
          sf.ebgp sf.sc sf.sec
        refine ⟨x.asPath, by rw [ha, hpath], hpo, hco, by rw [hge, hgen, hg], by rw [hnr', hnr], hb,
          hnh' hnh, fun hall => hall x hxb' hxd, hw, hlp⟩
      · have := (base_facts hN k hxb').2
        rw [this] at hxbgp; cases hxbgp
  · rcases hx' with hxb' | hxb'
    · have := rinv_parts (hinv.1 x hxb' hxd)
      simp [Route.isBgpRoute, this.1, this.2.1] at hnb
    · have hbf := base_facts hN k hxb'
      have hk0 := (facts hN k).base x hxb' hxd
      rw [exportMain_eq sf.exportId x hbf.1] at he
      simp only [Except.ok.injEq, Option.some.injEq] at he
      subst he
      obtain ⟨_, ha, hco, hb, hge, hnr', _, hnh', hw, hlp, _⟩ := postExport_spec (nh := none) (s := s)
        (pre := Bgp.fromMainRib x s.localEnd.process.routerId (some s.localIp)
          (Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp))
          (if s.isEbgp then .bgp else .ibgp) .redistribute) sf.ebgp sf.sc sf.sec
      refine ⟨#[], ?_, ?_, hco, ?_, ?_, hb, hnh' _ rfl, fun _ => by simp [hk0], hw, hlp⟩
      · rw [ha]; rfl
      · simp [pathOkB, gB, hk0]
      · rw [hge]; rfl
      · rw [hnr']; rfl

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- `bgpCandidates_from`, keeping which redistribution policy a route comes from. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ bgpOrigination r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
    (∃ a ∈ r.announcements, Bgp.announcementRoute r.config p a = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) ∨
    (∃ a ∈ input, ∃ e, r.externalPeers.find? (·.1 == a.1) = some e ∧
      Bgp.importRoute r.config e.2 a.2 = .ok (some y)) ∨
    (∃ ys, Bgp.aggregateRoutes r.config p
      (if r.config.generateBgpAggregatesFromMainRib then old.main
        else exposed (Bgp.ribSettings p) old.bgp old.bgpBest) oldMain = .ok ys ∧ y ∈ ys) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    cases hpol : name.bind r.config.routingPolicies.find? with
    | some pol =>
      rw [hpol] at hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, by unfold bgpOrigination; exact hnm, hpol, x,
        Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
    | none =>
      rw [hpol] at hzs
      simp [pure, Except.pure] at hzs; subst hzs; simp at hy
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      exact Or.inr (Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩)
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr (Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩))
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
          mem_ret_toArray hzs hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The parts of an update of a router of the fat tree. -/
theorem step_shape {N : Network} (hN : allOkB N = true) (v : Fin N.size) {X : Nat → RouterState}
    {st : RouterState} (h : N.routers[v].step N.routers X #[] = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      p.aggregates = #[] ∧
      N.routers[v].bgpStep N.routers X (X v) (Rib.ofRoutes (X v).main) #[] = .ok (st.bgp, st.bgpBest) ∧
      st.main = mainRib (N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have F := facts hN v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts h
  obtain ⟨p, hp, hagg, hmp⟩ := F.bgp
  rw [F.index] at hospf hisis hbgp hstat hgens
  refine ⟨p, hp, hmp, hagg, hbgp, ?_⟩
  have ho : N.routers[(v : Nat)].ospf = none := F.ospf
  have hi : N.routers[(v : Nat)].isis = none := F.isis
  have hcs : N.routers[(v : Nat)].conditionalStatics = #[] := F.condStat
  have hg : N.routers[(v : Nat)].vrf.generatedRoutes = #[] := F.gen
  have h1 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf; simp [ho, pure, Except.pure] at hospf; subst hospf; rfl
  have h2 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis; simp [hi, pure, Except.pure] at hisis; subst hisis; rfl
  have h3 : stat = #[] := by
    unfold Router.activeStatics at hstat
    simp [hcs, Router.collect, pure, Except.pure] at hstat; exact hstat
  have h4 : gens = #[] := by
    unfold Router.generated at hgens
    simp [hg, pure, Except.pure] at hgens; exact hgens
  rw [hmain, h1, h2, h3, h4, hp]
  simp only [Array.append_empty, exposed, hmp, Bool.not_false, ite_true]

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem states_eq {N : Network} (Y : Fin N.size → RouterState) (k : Fin N.size) :
    N.states Y k.val = Y k := by
  unfold Network.states; simp [k.isLt]

/-- A dst candidate of router `v`: an import from a neighbor, or (at `edge0_0`) its own route. -/
theorem cand_rinv {N : Network} (hN : allOkB N = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) (hagg : p.aggregates = #[]) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y v)
      (Rib.ofRoutes (N.states Y v).main) #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    rinvB (D N v) y = true := by
  have F := facts hN v
  rcases bgpCandidates_from' hc hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · -- originated
    rw [states_eq] at hx
    have hxd : x.network = FatTree.dst := (redistribute_network hred).symm.trans hyd
    by_cases hb : x.isBgpRoute = true
    · rw [redistribute_bgpRoute hb] at hred; cases hred
    rcases (hY v).2 x hx hxd with hxb | hxb
    · have := rinv_parts ((hY v).1 x hxb hxd)
      exact absurd (by simp [Route.isBgpRoute, this.1, this.2.1]) hb
    · have h := F.orig
      simp only [origOkB, hp, Bool.and_eq_true, List.all_eq_true] at h
      have h := h.2 (name, mech) hnm
      simp only [hpol, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h x hxb with h | h
      · exact absurd hxd h
      · rw [hred] at h
        simp only [Bool.and_eq_true] at h
        exact h.1.1.1
  · rw [F.ann] at ha; simp at ha
  · -- received from a neighbor
    have LF := linkFacts (F.links l hl)
    have hk' : N.routers[l.sender]'LF.lt = k := by
      rw [Array.getElem?_eq_getElem LF.lt] at hk; exact Option.some.inj hk
    subst hk'
    let kk : Fin N.size := ⟨l.sender, LF.lt⟩
    have hxs' : N.routers[kk].exports (Y kk) l.session.reverse = .ok xs := by
      rw [← states_eq Y kk]; exact hxs
    have hxd : x.network = FatTree.dst := (importRoute_network himp).1.symm.trans hyd
    obtain ⟨q, hq, hqok, hco, hge, _, hbs, _, _, _, _⟩ :=
      exports_dst hN kk (hY kk) LF.send hxs' hx hxd
    obtain ⟨a, ha, _, _, hpath, hcom, hgen, _, _, _, hbgp⟩ := import_spec LF.imp LF.ebgp himp
    have hdas : dA l.session.remoteAs = D N l.sender := by
      have := LF.send.das; rw [LF.sidx] at this; exact this
    refine rinv_of (by simp [hbgp]) (by rw [hgen, hge]) (by rw [hcom, hco]) ?_
    rw [hpath, hq]
    exact pathOk_prepend hqok hdas LF.dle (fun h0 => LF.d0s.mp h0)
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

/-- **The invariant is kept by every update.** -/
theorem inv_update {N : Network} (hN : allOkB N = true) (hS : N.stepCheck = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) :
    Inv N v (N.system.update v Y #[]) := by
  obtain ⟨st, hstep, hupd⟩ := update_ok N hS v Y #[] (by simp)
  rw [hupd]
  obtain ⟨p, hp, _, hagg, hbgp, hmain⟩ := step_shape hN v hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → rinvB (D N v) r = true := by
    intro r hr hrd
    have hr' : r ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y v).main)
        (N.states Y v).bgp cands).2 := by rw [← hres]; exact hr
    exact cand_rinv hN v Y hY hp hagg hc (mem_selectBgp (Or.inr hr')) hrd
  refine ⟨hbest, fun r hr hrd => ?_⟩
  rw [hmain] at hr
  rcases Array.mem_append.mp (mem_mainRib hr) with h | h
  · exact Or.inr h
  · exact Or.inl (Array.mem_filter.mp h).1

end FatTree.Plain.K20.Proof
