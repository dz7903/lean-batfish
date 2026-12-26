import experiments.fattree.runs.trial.Checks

/-!
# Safety: every route for `p` a router selects is marked external and for `S`
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Bgp LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The AS path of a route at router `i`: ASes outside the fabric, or of routers above `i`. -/
def PathOk (i : Fin network.size) (r : Route) : Prop :=
  ∀ seg ∈ r.asPath, ∀ a ∈ seg.asns, a < 4200000000 ∨ a ∈ above i

/-- A good route for `p`, for the tenants `S`, at router `i`. -/
def GoodR (S : List Nat) (i : Fin network.size) (r : Route) : Prop :=
  RtOk (KAt S i) r ∧ PathOk i r

/-- The invariant of router `i`. -/
def Inv (p : Prefix) (S : List Nat) (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgpBest, r.network = p → GoodR S i r) ∧
  (∀ r ∈ x.main, r.network = p → r.isBgpRoute = true)

theorem inv_empty (p : Prefix) (S : List Nat) (i : Fin network.size) : Inv p S i {} := by
  simp [Inv]

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem containsAs_false {p : AsPath} {n : Nat} (h : ∀ seg ∈ p, ∀ a ∈ seg.asns, a ≠ n) :
    AsPath.containsAs p n = false := by
  cases hc : AsPath.containsAs p n
  · rfl
  · exfalso
    simp only [AsPath.containsAs, Array.any_eq_true', AsSet.contains, Array.contains_iff_mem] at hc
    obtain ⟨seg, hseg, ha⟩ := hc
    exact h seg hseg n ha rfl

theorem allowAsPathOut_of {p : AsPath} {n : Nat} (h : AsPath.containsAs p n = false)
    (m : AllowRemoteAsOut) : allowAsPathOut p n m = true := by
  cases m <;> simp [allowAsPathOut, h]
  split
  · rfl
  · rename_i s hs
    cases hc : AsSet.contains s n
    · rfl
    · have : AsPath.containsAs p n = true := by
        simp only [AsPath.containsAs, Array.any_eq_true']
        exact ⟨s, Array.mem_of_getElem? hs, hc⟩
      rw [h] at this; cases this

/-- Where the routes a router sends come from: the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (h : k.exports ks s = .ok xs) (hadd : s.additionalPaths = false)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) (hrib : k.config.exportBgpFromBgpRib = true) :
    ∀ x ∈ xs, ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some x) := by
  intro x hx
  unfold Router.exports at h
  split at h
  · rename_i p hp
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    rw [hgen] at h
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq, Array.foldl_empty] at h
    subst h
    obtain ⟨q, hq, zs, hzs, hx⟩ := mem_collect hsent hx
    simp only [hadd, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hzs
    subst hzs
    simp at hx; subst hx
    unfold Router.exportPairs at hpairs
    rw [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    simp only [hrib, ite_true, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
    subst hpairs
    simp only [Array.append_empty] at hq
    obtain ⟨r, hr, ws, hws, hq⟩ := mem_collect hfrom (Array.mem_toList_iff.mp hq)
    simp only [hadd, Bool.false_eq_true, ite_false, Array.mem_toList_iff] at hr
    split at hws
    · obtain ⟨e, he, hws⟩ := bind_ok hws
      simp only [pure, Except.pure, Except.ok.injEq] at hws
      subst hws
      cases e with
      | none => simp at hq
      | some e =>
        simp at hq; subst hq
        exact ⟨r, hr, he⟩
    · simp [pure, Except.pure] at hws; subst hws; simp at hq
  · simp [pure, Except.pure] at h; subst h; simp at hx

theorem linkCheck_of (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    linkCheck i l = true := by
  have h := routerCheck_all i
  simp only [routerCheck, Bool.and_eq_true, Array.all_eq_true'] at h
  exact h.1.2 l hl

/-- The facts `linkCheck` gives about a link. -/
structure LinkFacts (i : Fin network.size) (l : BgpLink) (k : Fin network.size) : Prop where
  noAdd : l.session.reverse.additionalPaths = false
  noGen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  ebgpOut : l.session.reverse.isEbgp = true
  send : l.session.reverse.localEnd.af.capabilities.sendCommunity = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom
  ebgpIn : l.session.isEbgp = true
  asIn : l.session.localAs = asOf i
  asOut : l.session.remoteAs = asOf k
  ne : l.sender ≠ i.val
  exp : ∃ P, network.routers[k].config.routingPolicies.find?
      l.session.reverse.localEnd.af.exportPolicy = some P ∧
    callOk network.routers[k].config (defaultNames network.routers[k].config) policyFuel false P = true
  imp : ∃ P, l.session.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? = some P ∧
    callOk network.routers[i].config (defaultNames network.routers[i].config) policyFuel false P = true
  conn : ∃ b ∈ network.routers[i].base, b.nonRouting = false ∧ b.nonForwarding = false ∧
    b.network.containsIp l.session.remoteIp = true
  cross : ∀ S ∈ allS, match crossing S i k l with
    | none => False
    | some none => True
    | some (some a) =>
      bitsEq a (KAt S i) = true ∧ 4200000000 ≤ asOf i ∧ (above k).contains (asOf i) = false ∧
        asOf i ≠ asOf k ∧ (above i).contains (asOf k) = true ∧ (above k).all (above i).contains = true

theorem linkFacts (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ∃ hk : l.sender < network.size, LinkFacts i l ⟨l.sender, hk⟩ := by
  have h := linkCheck_of i hl
  unfold linkCheck at h
  by_cases hk : l.sender < network.size
  · rw [dif_pos hk] at h
    refine ⟨hk, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, bne_iff_ne, ne_eq,
      beq_iff_eq, List.all_eq_true, Array.any_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_, ?_⟩
    · split at h10
      · exact ⟨_, ‹_›, h10⟩
      · cases h10
    · split at h11
      · exact ⟨_, ‹_›, h11⟩
      · cases h11
    · obtain ⟨b, hb, hb'⟩ := h12
      exact ⟨b, hb, hb'.1.1, hb'.1.2, hb'.2⟩
    · intro S hS
      have := h13 S hS
      cases hc : crossing S i ⟨l.sender, hk⟩ l with
      | none => rw [hc] at this; cases this
      | some o =>
        cases o with
        | none => trivial
        | some a =>
          rw [hc] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq] at this
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
          exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [dif_neg hk] at h; cases h

/-- The facts `routerCheck` gives about a router. -/
structure RouterFacts (i : Fin network.size) : Prop where
  index : network.routers[i].index = i.val
  noAnn : network.routers[i].announcements = #[]
  noStat : network.routers[i].conditionalStatics = #[]
  noGen : network.routers[i].vrf.generatedRoutes = #[]
  noOspf : network.routers[i].ospf = none
  noIsis : network.routers[i].isis = none
  noAddPath : network.routers[i].addPathSessions = #[]
  cisco : useOutputAttributesFor network.routers[i].config = false
  fromRib : network.routers[i].config.exportBgpFromBgpRib = true
  fwd : fwdRouterB network.routers[i] = true
  bgp : ∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  base : ∀ b ∈ network.routers[i].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  ext : tierOf i = 2 →
    ∀ e ∈ network.routers[i].externalPeers, e.2.isEbgp = true ∧ 4200000000 ≤ e.2.localAs ∧
      (∃ b ∈ network.routers[i].base, b.nonRouting = false ∧ b.nonForwarding = false ∧
        b.network.containsIp e.1 = true) ∧
      ∃ P, e.2.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find? = some P ∧
        ∀ S ∈ allS, ∃ a, aProcess ⟨network.routers[i].config, KS S false false⟩ P = some (true, a) ∧
          bitsEq a (KAt S i) = true
  noExt : tierOf i ≠ 2 → network.routers[i].externalPeers = #[]
  coreExt : tierOf i = 2 → network.routers[i].externalPeers ≠ #[]

theorem routerFacts (i : Fin network.size) : RouterFacts i := by
  have h := routerCheck_all i
  simp only [routerCheck, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    beq_iff_eq, Array.all_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, h12, ?_, ?_, ?_⟩
  · split at h11
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h11
      exact ⟨p, hp, h11.1, h11.2⟩
    · cases h11
  · intro ht e he
    simp only [ht, ite_true, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
      Array.all_eq_true'] at h14
    have := h14.2 e he
    obtain ⟨ip, s⟩ := e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    refine ⟨h1, h2, ?_, ?_⟩
    · simp only [routerCheck.ir_base_conn, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨b, hb, hb'⟩ := h3
      exact ⟨b, hb, hb'.1.1, hb'.1.2, hb'.2⟩
    · split at h4
      · rename_i P hP
        refine ⟨P, hP, fun S hS => ?_⟩
        simp only [List.all_eq_true] at h4
        have := h4 S hS
        split at this
        · rename_i a ha; exact ⟨a, ha, this⟩
        · cases this
      · cases h4
  · intro ht
    simp only [ht, ite_false, Array.isEmpty_iff] at h14
    simpa using h14
  · intro ht
    simp only [ht, ite_true, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h14
    simpa using h14.1

theorem bits_of_eq {a b : Bits} (h : bitsEq a b = true) : ∀ c ∈ tracked, a c = b c := by
  simp only [bitsEq, List.all_eq_true, beq_iff_eq] at h; exact h

theorem rtOk_congr {a b : Bits} {r : Route} (h : RtOk a r) (hab : ∀ c ∈ tracked, a c = b c) :
    RtOk b r := ⟨h.bgp, fun c hc => by rw [h.bits c hc, hab c hc], h.nr, h.proto, h.gen⟩

/-- What crosses link `l` of router `i`, from a good route of its sender, is refused or good. -/
theorem cross_good {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hk : l.sender < network.size) {r' : Route} (hr : GoodR S ⟨l.sender, hk⟩ r')
    (hrn : r'.network = p) {x : Route}
    (hx : exportRoute network.routers[(⟨l.sender, hk⟩ : Fin network.size)].config
      l.session.reverse r' = .ok (some x))
    {y : Route} (hy : importRoute network.routers[i].config l.session x = .ok (some y)) :
    GoodR S i y ∧ y.network = p := by
  obtain ⟨_, F⟩ := linkFacts i hl
  have Rk := routerFacts ⟨l.sender, hk⟩
  have Ri := routerFacts i
  have hc := F.cross S hS
  obtain ⟨P, hP, _⟩ := F.exp
  obtain ⟨P', hP', _⟩ := F.imp
  simp only [crossing, hP, hP'] at hc
  cases habs : aProcess ⟨network.routers[(⟨l.sender, hk⟩ : Fin network.size)].config,
      KAt S ⟨l.sender, hk⟩⟩ P with
  | none => rw [habs] at hc; exact hc.elim
  | some v =>
    obtain ⟨acc, a⟩ := v
    obtain ⟨hacc, hzok, hzpath, hznh, hznet⟩ :=
      export_some hr.1 (hrn ▸ hp) Rk.cisco hP F.ebgpOut F.send habs hx
    subst hacc
    rw [habs] at hc
    simp only at hc
    have hxb := hzok.bgp
    cases hcont : AsPath.containsAs x.asPath l.session.localAs with
    | true => rw [import_loop hxb hcont] at hy; cases hy
    | false =>
    cases habs' : aProcess ⟨network.routers[i].config, a⟩ P' with
    | none => rw [habs'] at hc; exact hc.elim
    | some v' =>
      obtain ⟨acc', a'⟩ := v'
      have hi := import_spec hzok (hznet ▸ hrn ▸ hp) Ri.cisco hznh hcont F.ebgpIn hP' habs' hy
      cases acc' with
      | false => have := hi.1 rfl; cases this
      | true =>
        obtain ⟨w, hw, hwok, hwpath, _, hwnet⟩ := hi.2 rfl
        cases hw
        rw [habs'] at hc
        simp only at hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
        refine ⟨⟨rtOk_congr hwok (bits_of_eq h1), ?_⟩, by rw [hwnet, hznet, hrn]⟩
        intro seg hseg n hn
        rw [hwpath, hzpath] at hseg
        simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at hseg
        rcases hseg with rfl | hseg
        · simp [AsSet.single] at hn
          subst hn
          right
          have : l.session.reverse.localAs = asOf ⟨l.sender, hk⟩ := F.asOut
          rw [this]
          simpa using h5
        · rcases hr.2 seg hseg n hn with h | h
          · exact Or.inl h
          · right
            simp only [List.all_eq_true] at h6
            simpa using h6 n h

/-- An announcement of `p` in order is a route for `S` with no mark of the fabric. -/
theorem announce_ok {S : List Nat} (hS : S ∈ allS) {a : Ip × Route}
    (hann : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hord : InOrder S a.2) : RtOk (KS S false false) a.2 := by
  obtain ⟨net, asp, comms, med, origin, ha⟩ := hann
  obtain ⟨hten, hdown, hext, hnoexp, hnoadv, _⟩ := hord
  have hK := ks_tracked S hS false false
  refine ⟨by rw [ha]; rfl, fun c hc => ?_, by rw [ha]; rfl, by rw [ha]; rfl, by rw [ha]; rfl⟩
  have hcomm : a.2.communities = communitiesOf a.2 := rfl
  rw [hcomm]
  rcases mem_tracked hc with ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [hK.1 t ht]
    have ht' : 1 ≤ t ∧ t ≤ 8 := by simp at ht; omega
    have := hten t ht'.1 ht'.2
    cases h : (communitiesOf a.2).contains (tenantTag t) <;> simp_all
  · rw [hK.2.1]; exact hdown
  · rw [hK.2.2.1]; exact hext
  · rw [hK.2.2.2.1]; exact hnoexp
  · rw [hK.2.2.2.2]; exact hnoadv

/-- What a core imports from the WAN for `p` is good. -/
theorem wan_good {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {i : Fin network.size} (hcore : tierOf i = 2) {e : Ip × Bgp.Session}
    (he : e ∈ network.routers[i].externalPeers) {a : Ip × Route}
    (hann : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hord : InOrder S a.2) (hnet : a.2.network = p) {y : Route}
    (hy : importRoute network.routers[i].config e.2 a.2 = .ok (some y)) :
    GoodR S i y ∧ y.network = p := by
  have Ri := routerFacts i
  obtain ⟨hebgp, has, _, P, hP, hwan⟩ := Ri.ext hcore e he
  obtain ⟨b, hb, hbits⟩ := hwan S hS
  have hok := announce_ok hS hann hord
  obtain ⟨net, asp, comms, med, origin, ha⟩ := hann
  have hpath : ∀ seg ∈ a.2.asPath, ∀ n ∈ seg.asns, n < 4200000000 := hord.2.2.2.2.2
  have hloop : AsPath.containsAs a.2.asPath e.2.localAs = false :=
    containsAs_false fun seg hseg n hn => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpath seg hseg n hn) has)
  have hnh : a.2.nextHop = .ip a.1 := by rw [ha]; rfl
  have hi := import_spec hok (hnet ▸ hp) Ri.cisco hnh hloop hebgp hP hb hy
  obtain ⟨w, hw, hwok, hwpath, _, hwnet⟩ := hi.2 rfl
  cases hw
  refine ⟨⟨rtOk_congr hwok (bits_of_eq hbits), ?_⟩, by rw [hwnet, hnet]⟩
  intro seg hseg n hn
  rw [hwpath] at hseg
  exact Or.inl (hpath seg hseg n hn)

theorem stat_empty {i : Fin network.size} {main : Rib} {stat : Array Route}
    (h : network.routers[i].activeStatics main = .ok stat) : stat = #[] := by
  have := (routerFacts i).noStat
  unfold Router.activeStatics at h
  rw [this] at h
  simp [Router.collect, pure, Except.pure] at h
  first | exact h | exact h.symm

theorem gens_empty {i : Fin network.size} {main : Array Route} {gens : Array Route}
    (h : network.routers[i].generated main = .ok gens) : gens = #[] := by
  have := (routerFacts i).noGen
  unfold Router.generated at h
  simp only [Fin.getElem_fin] at this h
  simp [this, pure, Except.pure] at h
  first | exact h | exact h.symm

theorem ospf_empty {i : Fin network.size} {X : Nat → RouterState} {old : RouterState} {res}
    (h : network.routers[i].ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  have := (routerFacts i).noOspf
  unfold Router.ospfStep at h
  simp only [Fin.getElem_fin] at this h
  simp [this, pure, Except.pure] at h
  subst h; rfl

theorem isis_empty {i : Fin network.size} {X : Nat → RouterState} {old : RouterState} {res}
    (h : network.routers[i].isisStep network.routers X old = .ok res) : res.2.2 = #[] := by
  have := (routerFacts i).noIsis
  unfold Router.isisStep at h
  simp only [Fin.getElem_fin] at this h
  simp [this, pure, Except.pure] at h
  subst h; rfl

theorem exposed_eq {p : BgpProcess} (hmp : (Bgp.ribSettings p).multipath = false)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  simp [exposed, hmp]

/-- The main RIB of a router after an update: base routes and best BGP paths. -/
theorem main_of_step {i : Fin network.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers X x = .ok st) :
    st.main = mainRib (network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨bp, hbp, _, hmp⟩ := (routerFacts i).bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  rw [hmain, stat_empty hstat, gens_empty hgens, ospf_empty hospf, isis_empty hisis, hbp]
  simp [exposed_eq hmp]

/-- **The invariant is kept by every update.** -/
theorem inv_update {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {W : List (Fin network.size)} (i : Fin network.size) (Y : network.system.States)
    (x : Input) (hx : Announced network p S W i x) (hY : ∀ k, Inv p S k (Y k)) :
    Inv p S i (network.system.update i Y x) := by
  have Ri := routerFacts i
  obtain ⟨bp, hbp, hagg, hmp⟩ := Ri.bgp
  have hold : network.states Y network.routers[i].index = Y i := by
    rw [Ri.index]; exact states_eq Y i i.2
  show Inv p S i (network.routers[i].update network.routers (network.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
      step_parts hst
    rw [hold] at hbgp
    obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hbp hbgp
    have hbest : ∀ r ∈ st.bgpBest, r.network = p → GoodR S i r := by
      intro r hr hrp
      have hrc : r ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact hr))
      rcases bgpCandidates_from hcands hrc with
        ⟨pol, mech, y, hy, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x', hx', himp⟩ |
        ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hrys⟩
      · exfalso
        cases hb : y.isBgpRoute with
        | true => rw [redistribute_bgpRoute hb] at hred; cases hred
        | false =>
          have := redistribute_network hred
          have := (hY i).2 y hy (by rw [← this, hrp])
          rw [hb] at this; cases this
      · rw [Ri.noAnn] at ha; simp at ha
      · obtain ⟨hk', hkeq⟩ := Array.getElem?_eq_some_iff.mp hk
        subst hkeq
        obtain ⟨r', hr', hexp⟩ := exports_from hxs (linkFacts i hl).2.noAdd (linkFacts i hl).2.noGen
          (routerFacts ⟨l.sender, hk'⟩).fromRib x' hx'
        rw [states_eq Y l.sender hk'] at hr'
        have h1 := (importRoute_network himp).1
        have h2 := (exportRoute_network hexp).1
        have hr'p : r'.network = p := by rw [← h2, ← h1, hrp]
        exact (cross_good hp hS hl hk' ((hY _).1 r' hr' hr'p) hr'p hexp himp).1
      · have he' := Array.mem_of_find?_eq_some he
        by_cases hcore : tierOf i = 2
        · have h1 := (importRoute_network himp).1
          have hap : a.2.network = p := by rw [← h1, hrp]
          exact (wan_good hp hS hcore he' (hx.1 a ha) (hx.2.1 a ha hap) hap himp).1
        · rw [Ri.noExt hcore] at he'; simp at he'
      · obtain ⟨ag, hag, _⟩ := aggregateRoutes_network hys r hrys
        rw [hagg] at hag; simp at hag
    refine ⟨hbest, fun r hr hrp => ?_⟩
    rw [main_of_step hst] at hr
    have hr := mem_mainRib hr
    simp only [Array.mem_append, Array.mem_filter] at hr
    rcases hr with hr | ⟨hr, _⟩
    · exfalso
      obtain ⟨q, hq, hqc⟩ := Ri.base r hr
      rw [hrp, hp q hq] at hqc; cases hqc
    · have := (hbest r hr hrp).1
      simp [Route.isBgpRoute, this.bgp, this.gen]
  · rw [hold]; exact hY i

end FatTree.Exits.K4.Trial
