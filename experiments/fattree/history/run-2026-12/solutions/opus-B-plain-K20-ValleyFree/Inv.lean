import experiments.fattree.runs.trial.Update

/-!
# The invariant, and what an update makes of the destination's routes

Every route for the destination a router holds in its BGP RIB is good (`BgpOk`): at
`edge0_0` one it originated with an empty AS path (`OriginOk`); elsewhere a route learned
over eBGP with weight 0, the default local preference, no communities and an AS path that is
a walk to `edge0_0` (`LearnedOk`). Its main RIB holds, for the destination, the connected
route at `edge0_0` and good learned routes elsewhere.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] network

/-! ## AS paths as lists -/

/-- An AS path that is the walk `l` from AS `b`. -/
def GoodPath (b : Nat) (p : AsPath) : Prop :=
  ∃ l : List Nat, p = (l.map AsSet.single).toArray ∧ WalkFrom b l

theorem length_singles (l : List Nat) : AsPath.length (l.map AsSet.single).toArray = l.length := by
  unfold AsPath.length
  rw [List.filter_toArray', List.size_toArray, List.filter_map]
  have : List.filter ((fun x => !x.confederation) ∘ AsSet.single) l = l := by
    apply List.filter_eq_self.mpr; intro a _; rfl
  rw [this]
  exact List.length_map _
  exact List.size_toArray
theorem prepend_singles (a : Nat) (l : List Nat) :
    #[AsSet.single a] ++ (l.map AsSet.single).toArray = ((a :: l).map AsSet.single).toArray := by
  apply Array.ext'
  simp only [Array.toList_append, List.map_cons]
  rfl
theorem containsAs_singles (l : List Nat) (b : Nat) :
    Bgp.AsPath.containsAs (l.map AsSet.single).toArray b = true ↔ b ∈ l := by
  unfold Bgp.AsPath.containsAs
  rw [← Array.any_toList]
  simp only [List.any_map, List.any_eq_true, Function.comp, Bgp.AsSet.contains, AsSet.single]
  constructor
  · rintro ⟨a, ha, h⟩
    have : b = a := by simpa using h
    exact this ▸ ha
  · intro h; exact ⟨b, h, by simp⟩
theorem walk_mem_origin {b : Nat} {l : List Nat} (h : WalkFrom b l) : asv o ∈ b :: l := by
  cases l with
  | nil => simp only [WalkFrom] at h; simp [h]
  | cons c l => exact List.mem_cons_of_mem _ (walk_origin b (c :: l) h (by simp))

/-! ## Good routes -/

/-- A route `edge0_0` originates for the destination. -/
def OriginOk (z : Route) : Prop :=
  z.protocol = .bgp ∧ z.nonRouting = true ∧ z.generated = false ∧
    ∃ a, z.bgp = some a ∧ a.asPath = #[] ∧ a.communities = {} ∧ a.receivedFrom = .self

/-- A route router `v` learned for the destination. -/
def LearnedOk (v : Nat) (z : Route) : Prop :=
  z.protocol = .bgp ∧ z.nonRouting = false ∧ z.generated = false ∧
    ∃ a, z.bgp = some a ∧ a.communities = {} ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
      a.originMechanism = .learned ∧ GoodPath (asv v) a.asPath

def BgpOk (v : Nat) (z : Route) : Prop := if v = o then OriginOk z else LearnedOk v z

/-- What every good route has. -/
theorem BgpOk.attrs {v : Nat} {z : Route} (h : BgpOk v z) :
    z.protocol = .bgp ∧ z.generated = false ∧ ∃ a, z.bgp = some a ∧ a.communities = {} ∧
      GoodPath (asv v) a.asPath := by
  unfold BgpOk at h
  split at h
  · rename_i hv
    obtain ⟨h1, _, h3, a, ha, hp, hc, _⟩ := h
    refine ⟨h1, h3, a, ha, hc, [], by simp [hp], ?_⟩
    simp only [WalkFrom, hv]
  · obtain ⟨h1, _, h3, a, ha, hc, _, _, _, hp⟩ := h
    exact ⟨h1, h3, a, ha, hc, hp⟩

def DstOk (v : Fin n) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, r.network = FatTree.dst → BgpOk v r) ∧
  (∀ r ∈ x.bgpBest, r.network = FatTree.dst → BgpOk v r) ∧
  (∀ r ∈ x.main, r.network = FatTree.dst →
    if v.1 = o then r ∈ (network.routers[v]).base else LearnedOk v r)

/-- The invariant. -/
def Inv (v : Fin n) (x : RouterState) : Prop := AllFwd x ∧ DstOk v x

theorem inv_empty (v : Fin n) : Inv v {} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy; simp [RouterState.routes] at hy
  all_goals intro r hr; simp at hr

theorem states_fin (Y : Fin n → RouterState) (w : Fin n) : network.states Y w.1 = Y w := by
  unfold Network.states
  rw [dif_pos w.2]

/-! ## Where candidates come from -/

/-- `bgpCandidates_from`, with the origination policy that redistributed a route. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) ∧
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
  have hy' := mem_evictSameSource hy
  simp only [Array.mem_append] at hy'
  rcases hy' with (hy' | hy') | hy'
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy'⟩ := mem_collect horig (mem_localBest hy')
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy'
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy'⟩ := mem_collect hzs hy'
      exact ⟨name, mech, pol, hnm, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy'⟩
  · right
    have hy := (Array.mem_filter.mp hy').1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      exact Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩)
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        exact Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
          mem_ret_toArray hzs hy⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy'⟩)))

/-! ## Routes received over a session -/

theorem received_spec {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n)
    {l : BgpLink} (hl : l ∈ (network.routers[v]).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (network.states Y l.sender) l.session.reverse = .ok xs) {x : Route}
    (hx : x ∈ xs) {y : Route}
    (hy : Bgp.importRoute (network.routers[v]).config l.session x = .ok (some y))
    (hd : y.network = FatTree.dst) :
    v.1 ≠ o ∧ LearnedOk v y ∧ ∃ a, y.bgp = some a ∧ a.receivedFrom = .ip l.session.remoteIp ∧
      ∃ hu : l.sender < n, ∃ r' ∈ (Y ⟨l.sender, hu⟩).bgpBest, r'.network = FatTree.dst ∧
        ∃ a', r'.bgp = some a' ∧ a.asPath = #[AsSet.single (asv l.sender)] ++ a'.asPath := by
  have lf := linkFacts ((facts v).links l hl)
  let u : Fin n := ⟨l.sender, lf.lt⟩
  have hkk : k = network.routers[u] := by
    rw [Array.getElem?_eq_getElem lf.lt] at hk
    exact (Option.some.inj hk).symm
  subst hkk
  have fu := facts u
  rw [states_fin Y u] at hxs
  obtain ⟨r', hr', hexp⟩ := exports_from hxs fu.ribExport lf.noAdd lf.noGen hx
  have hnet : r'.network = FatTree.dst := by
    rw [← (exportRoute_network hexp).1, ← (importRoute_network hy).1, hd]
  have hok := (hY u).2.2.1 r' hr' hnet
  obtain ⟨hproto, hgen, a', ha', hcomm, l', hp', hw⟩ := hok.attrs
  have hexp' := exportRoute_eq (c := network.routers[u].config) lf.plain ha' hcomm
    (by rw [hproto]; decide)
  rw [hexp] at hexp'
  have hxe : x = sentRoute l.session.reverse r' a' := Option.some.inj (Except.ok.inj hexp')
  subst hxe
  have himp := importRoute_eq (c := (network.routers[v]).config) lf.ebgp lf.noImport
    (r := sentRoute l.session.reverse r' a') rfl (ip := l.session.reverse.localIp) rfl
  rw [hy] at himp
  have hpath : #[AsSet.single l.session.reverse.localAs] ++ a'.asPath =
      ((asv l.sender :: l').map AsSet.single).toArray := by
    rw [hp', prepend_singles]
    simp only [Bgp.Session.reverse, lf.remoteAs]
  split at himp
  · cases himp
  · rename_i hnc
    have hye : y = recvRoute l.session (sentRoute l.session.reverse r' a') _ l.session.reverse.localIp :=
      Option.some.inj (Except.ok.inj himp)
    rw [hpath, containsAs_singles, lf.localAs] at hnc
    have hvo : v.1 ≠ o := by
      intro hvo
      apply hnc
      rw [hvo]
      exact walk_mem_origin hw
    refine ⟨hvo, ?_, _, by rw [hye]; rfl, by rfl, lf.lt, r', hr', hnet, a', ha', ?_⟩
    · subst hye
      refine ⟨rfl, rfl, hgen, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact ⟨_, hpath, lf.step, hw⟩
    · show #[AsSet.single l.session.remoteAs] ++ a'.asPath = _
      rw [lf.remoteAs]

/-! ## The candidates of an update -/

theorem originRoute_ok {z : Route} (h : originRouteB z = true) : OriginOk z := by
  unfold originRouteB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · rename_i a ha
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨h1, h2, h3, a, ha, h4.1.1, h4.1.2, h4.2⟩
  · cases h4

theorem origin_spec {r : Router} {p : BgpProcess} (hp : r.bgp = some p) (h : originB r = true) :
    ∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      (∃ b ∈ r.base, b.network = FatTree.dst) ∧
      ∀ b ∈ r.base, b.network = FatTree.dst → b.nonRouting = false ∧
        ∃ z, Bgp.redistribute r.config p pol .redistribute b = .ok (some z) ∧ OriginOk z := by
  unfold originB at h
  rw [hp] at h
  dsimp only at h
  split at h
  · rename_i pol hpol
    simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', Bool.or_eq_true,
      Bool.not_eq_true'] at h
    refine ⟨pol, hpol, ?_, ?_⟩
    · obtain ⟨b, hb, hd⟩ := h.1
      exact ⟨b, hb, by simpa [dstB] using hd⟩
    · intro b hb hd
      rcases h.2 b hb with h' | h'
      · simp [dstB, hd] at h'
      · refine ⟨h'.1, ?_⟩
        have h2 := h'.2
        split at h2
        · rename_i z hz
          exact ⟨z, hz, originRoute_ok h2⟩
        · cases h2
  · cases h

theorem cands_spec {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n)
    {p : BgpProcess} (hp : (network.routers[v]).bgp = some p) {cands : Array Route}
    (h : (network.routers[v]).bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) {y : Route} (hy : y ∈ cands)
    (hd : y.network = FatTree.dst) :
    (v.1 = o → OriginOk y) ∧
    (v.1 ≠ o → LearnedOk v y ∧ ∃ l ∈ (network.routers[v]).bgpLinks, ∃ a, y.bgp = some a ∧
      a.receivedFrom = .ip l.session.remoteIp ∧
      ∃ hu : l.sender < n, ∃ r' ∈ (Y ⟨l.sender, hu⟩).bgpBest, r'.network = FatTree.dst ∧
        ∃ a', r'.bgp = some a' ∧ a.asPath = #[AsSet.single (asv l.sender)] ++ a'.asPath) := by
  have fv := facts v
  rcases bgpCandidates_from' h hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · have hxd : x.network = FatTree.dst := by rw [← redistribute_network hred, hd]
    have hmain := (hY v).2.2.2 x hx hxd
    by_cases hvo : v.1 = o
    · rw [if_pos hvo] at hmain
      refine ⟨fun _ => ?_, fun h => absurd hvo h⟩
      obtain ⟨pol', hpol', _, hbase⟩ := origin_spec hp (fv.origin hvo)
      rw [fv.ribExport] at hnm
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpol'] at hpol
        cases hpol
        obtain ⟨_, z, hz, hzok⟩ := hbase x hmain hxd
        rw [hz] at hred
        cases hred
        exact hzok
      · obtain ⟨p', hp', _, _, hnone⟩ := fv.bgp
        rw [hp] at hp'
        cases hp'
        rw [hnone] at hpol
        cases hpol
    · rw [if_neg hvo] at hmain
      exfalso
      obtain ⟨_, _, hg, a, ha, _⟩ := hmain
      have hb : x.isBgpRoute = true := by simp [Route.isBgpRoute, ha, hg]
      rw [redistribute_bgpRoute hb] at hred
      cases hred
  · rw [fv.announcements] at ha; simp at ha
  · have := received_spec hY v hl hk hxs hx himp hd
    exact ⟨fun h => absurd h this.1, fun _ => ⟨this.2.1, l, hl, this.2.2⟩⟩
  · simp at ha
  · obtain ⟨_, hp', hagg, _⟩ := fv.bgp
    rw [hp] at hp'
    cases hp'
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha
    simp at ha

/-! ## An update -/

theorem allFwd_states {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · intro y hy; simp [RouterState.routes] at hy

/-- What an update of router `v` is made of, when every router satisfies the invariant. -/
theorem update_spec {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n) :
    ∃ st p cands, network.system.update v Y #[] = st ∧ (network.routers[v]).bgp = some p ∧
      (network.routers[v]).bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib ((network.routers[v]).base ++ st.bgpBest.filter (!·.nonRouting)) ∧
      AllFwd st := by
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  have fv := facts v
  obtain ⟨p, hp, _, hmp, _⟩ := fv.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  rw [fv.index, states_fin Y v] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, p, cands, hup, hp, hc, heq, ?_, step_fwd hst fv.fwd (allFwd_states hY) (by simp)⟩
  simp only [Router.ospfStep, fv.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  subst hospf
  simp only [Router.isisStep, fv.isis, pure, Except.pure, Except.ok.injEq] at hisis
  subst hisis
  simp only [Router.activeStatics, fv.statics, Array.toList_empty, Router.collect, pure,
    Except.pure, Except.ok.injEq] at hstat
  subst hstat
  simp only [Router.generated, fv.generated, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at hgens
  subst hgens
  rw [hmain, hp]
  simp [exposed, hmp]

theorem bgpOk_of_cand {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n)
    {p : BgpProcess} (hp : (network.routers[v]).bgp = some p) {cands : Array Route}
    (h : (network.routers[v]).bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) {y : Route} (hy : y ∈ cands)
    (hd : y.network = FatTree.dst) : BgpOk v y := by
  have hs := cands_spec hY v hp h hy hd
  unfold BgpOk
  split
  · exact hs.1 ‹_›
  · exact (hs.2 ‹_›).1

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, p, cands, hup, hp, hc, heq, hmain, hfwd⟩ := update_spec hY v
  rw [hup]
  have hsel : ∀ r, r ∈ st.bgp ∨ r ∈ st.bgpBest → r ∈ cands := by
    intro r hr
    apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp)
    rw [← heq]
    exact hr
  refine ⟨hfwd, fun r hr hd => bgpOk_of_cand hY v hp hc (hsel r (Or.inl hr)) hd,
    fun r hr hd => bgpOk_of_cand hY v hp hc (hsel r (Or.inr hr)) hd, fun r hr hd => ?_⟩
  rw [hmain] at hr
  rcases Array.mem_append.mp (mem_mainRib hr) with hb | hb
  · rw [if_pos ((facts v).base r hb hd)]
    exact hb
  · obtain ⟨hb, hnr⟩ := Array.mem_filter.mp hb
    have hok := bgpOk_of_cand hY v hp hc (hsel r (Or.inr hb)) hd
    unfold BgpOk at hok
    split at hok
    · rename_i hvo
      simp only [Bool.not_eq_true'] at hnr
      rw [hok.2.1] at hnr
      cases hnr
    · rename_i hvo
      rw [if_neg hvo]
      exact hok

end FatTree.Plain.K20.Sol
