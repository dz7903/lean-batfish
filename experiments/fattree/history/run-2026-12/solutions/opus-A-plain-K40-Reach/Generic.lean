import experiments.fattree.runs.trial.Transfer
import experiments.fattree.spec.Properties.Reach

/-!
# Every router selects a route for the destination: the generic argument

For a network `N` whose routers pass a computed check (`netOkB`): every BGP session is eBGP
with no policy but Batfish's generated accept-all export policy, and a function `D` from AS
numbers to distances from the origin `o` is consistent along sessions. Then, under every fair
schedule, every router eventually selects a route for `FatTree.dst`.
-/

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

/-! ## Paths whose ASes are close to the origin -/

/-- An AS path, read from the neighbor towards the origin, whose segments are single ordinary
ASes, the one at position `k` with distance at most `n - 1 - k` from the origin. -/
def GP (D : Nat → Nat) : List AsSet → Prop
  | [] => True
  | s :: rest => s.confederation = false ∧ s.asns.size = 1 ∧ (∀ x ∈ s.asns, D x ≤ rest.length) ∧
      GP D rest

theorem GP_contains {D : Nat → Nat} : ∀ {l : List AsSet} {asn : Nat}, GP D l →
    l.any (Bgp.AsSet.contains · asn) = true → D asn < l.length
  | [], _, _, h => by simp at h
  | s :: rest, asn, ⟨_, _, hs, hr⟩, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at h
      have := hs asn h; simp; omega
    · have := GP_contains hr h; simp; omega

theorem GP_length {D : Nat → Nat} : ∀ {l : List AsSet}, GP D l →
    (l.filter (!·.confederation)).length = l.length
  | [], _ => rfl
  | s :: rest, ⟨hc, _, _, hr⟩ => by simp [hc, GP_length hr]

theorem asPath_length {D : Nat → Nat} {p : AsPath} (h : GP D p.toList) : p.length = p.size := by
  unfold AsPath.length
  rw [Array.size_eq_length_toList, Array.toList_filter, GP_length h, Array.length_toList]

/-! ## The network's facts -/

section
variable (N : Network)

/-- The AS of router `i`: the local AS of its first session. -/
def asn (i : Nat) : Nat := ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The distance of router `i` from the origin. -/
def dist (D : Nat → Nat) (i : Nat) : Nat := D (asn N i)

/-- What one session of router `i` must satisfy. -/
def linkOkB (D : Nat → Nat) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    l.sender != i && sessionOkB k.config l.session && k.bgp.isSome &&
    l.session.localAs == asn N i && l.session.remoteAs == asn N l.sender &&
    decide (dist N D i ≤ dist N D l.sender + 1) &&
    l.session.remoteEnd.peer.generatedRoutes.isEmpty &&
    l.session.remoteEnd.af.capabilities.advertiseInactive &&
    r.base.any (fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
      b.network == Prefix.make l.session.remoteIp b.network.len) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender)

/-- What router `i` must satisfy. -/
def routerOkB (D : Nat → Nat) (o : Nat) (conn : Route) (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  (match r.bgp with
    | some p => !(p.multipathEbgp || p.multipathIbgp) && p.aggregates.isEmpty &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  r.announcements.isEmpty && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.config.exportBgpFromBgpRib &&
  r.base.all (fun b => b.network != FatTree.dst || (i == o && b == conn)) &&
  r.bgpLinks.all (linkOkB N D i r) &&
  (if i == o then dist N D i == 0 && r.base.contains conn
   else dist N D i != 0 && r.bgpLinks.any (fun l => dist N D l.sender + 1 == dist N D i))

/-- What the origin's route must satisfy: `L` is what the origin's redistribution policy makes
of its connected route `conn` for the destination. -/
def originOkB (o : Nat) (conn L : Route) : Bool :=
  conn.network == FatTree.dst && conn.admin == 0 && conn.metric == 0 && !conn.nonRouting &&
  L.network == FatTree.dst && L.nonRouting && !L.generated &&
  (match L.bgp with
    | some a => !a.communities.contains Bgp.noAdvertise && !a.communities.contains Bgp.noExport &&
        a.asPath.isEmpty
    | none => false) &&
  (match N.routers[o]? with
    | none => false
    | some r => match r.bgp with
      | none => false
      | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
        | none => false
        | some pol => match Bgp.redistribute r.config p pol .redistribute conn with
          | .ok (some L') => L' == L
          | _ => false)

/-- The whole check. -/
def netOkB (D : Nat → Nat) (o : Nat) (conn L : Route) (dmax : Nat) : Bool :=
  N.stepCheck && originOkB N o conn L && decide (o < N.size) &&
  (List.range N.size).all fun i => match N.routers[i]? with
    | none => false
    | some r => routerOkB N D o conn i r && decide (dist N D i ≤ dmax)

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

/-- **Where candidates come from** (`bgpCandidates_from`, keeping which redistribution policy
made a redistributed route). -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech, (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) ∧ ∃ pol,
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
    obtain ⟨⟨name, mech⟩, hmem, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, hmem, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

theorem linkOk_spec {i : Nat} {r : Router} {l : BgpLink} (h : linkOkB N D i r l = true) :
    ∃ k, N.routers[l.sender]? = some k ∧ l.sender ≠ i ∧ sessionOkB k.config l.session = true ∧
      (∃ p, k.bgp = some p) ∧ l.session.localAs = asn N i ∧ l.session.remoteAs = asn N l.sender ∧
      dist N D i ≤ dist N D l.sender + 1 ∧ l.session.remoteEnd.peer.generatedRoutes = #[] ∧
      l.session.remoteEnd.af.capabilities.advertiseInactive = true ∧
      (∃ b ∈ r.base, b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false ∧
        b.nonForwarding = false ∧ b.network = Prefix.make l.session.remoteIp b.network.len) ∧
      (∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender) := by
  unfold linkOkB at h
  split at h
  · cases h
  rename_i k hk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
    Array.isEmpty_iff, Array.any_eq_true, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hs⟩, hb⟩, hla⟩, hra⟩, hd⟩, hg⟩, hadv⟩, hbase⟩, hdist⟩ := h
  refine ⟨k, hk, hne, hs, hb, hla, hra, hd, hg, hadv, ?_, ?_⟩
  · obtain ⟨j, hj, hbj⟩ := hbase
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hbj
    exact ⟨_, Array.getElem_mem hj, h1, h2, h3, h4, h5⟩
  · intro l' hl' heq
    rcases hdist l' hl' with h | h
    · exact absurd heq h
    · exact h

theorem netOk_router (hc : netOkB N D o conn L dmax = true) (i : Nat) (hi : i < N.size) :
    routerOkB N D o conn i N.routers[i] = true ∧ dist N D i ≤ dmax := by
  simp only [netOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have := hc.2 i hi
  simp only [Array.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem netOk_step (hc : netOkB N D o conn L dmax = true) : N.stepCheck = true := by
  simp only [netOkB, Bool.and_eq_true] at hc; exact hc.1.1.1

theorem netOk_origin (hc : netOkB N D o conn L dmax = true) : originOkB N o conn L = true := by
  simp only [netOkB, Bool.and_eq_true] at hc; exact hc.1.1.2

theorem netOk_o (hc : netOkB N D o conn L dmax = true) : o < N.size := by
  simp only [netOkB, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2

theorem routerOk_spec {i : Nat} {r : Router} (h : routerOkB N D o conn i r = true) :
    r.index = i ∧ (∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
        p.aggregates = #[] ∧ p.independentNetworkPolicy = none) ∧
      r.announcements = #[] ∧ r.ospf = none ∧ r.isis = none ∧ r.conditionalStatics = #[] ∧
      r.vrf.generatedRoutes = #[] ∧ r.config.exportBgpFromBgpRib = true ∧
      (∀ b ∈ r.base, b.network = FatTree.dst → i = o ∧ b = conn) ∧
      (∀ l ∈ r.bgpLinks, linkOkB N D i r l = true) ∧
      (i = o → dist N D i = 0 ∧ conn ∈ r.base) ∧
      (i ≠ o → dist N D i ≠ 0 ∧ ∃ l ∈ r.bgpLinks, dist N D l.sender + 1 = dist N D i) := by
  unfold routerOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hann⟩, hospf⟩, hisis⟩, hstat⟩, hgen⟩, hexp⟩, hbase⟩, hlinks⟩, hlast⟩ := h
  refine ⟨hidx, ?_, by simpa using hann, by simpa using hospf, by simpa using hisis,
    by simpa using hstat, by simpa using hgen, hexp, ?_, ?_, ?_, ?_⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Array.isEmpty_iff,
        Option.isNone_iff_eq_none] at hbgp
      refine ⟨p, hp, ?_, hbgp.1.2, hbgp.2⟩
      simp [Bgp.ribSettings, hbgp.1.1.1, hbgp.1.1.2]
    · cases hbgp
  · intro b hb hn
    have := (Array.all_eq_true'.mp hbase) b hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hn h
    · exact h
  · exact Array.all_eq_true'.mp hlinks
  · intro hio
    rw [if_pos hio] at hlast
    simp only [Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem] at hlast
    exact hlast
  · intro hio
    rw [if_neg hio] at hlast
    simp only [ Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Array.any_eq_true, beq_iff_eq] at hlast
    obtain ⟨h1, j, hj, h2⟩ := hlast
    exact ⟨h1, _, Array.getElem_mem hj, h2⟩

theorem originOk_spec (h : originOkB N o conn L = true) :
    conn.network = FatTree.dst ∧ conn.admin = 0 ∧ conn.metric = 0 ∧ conn.nonRouting = false ∧
    L.network = FatTree.dst ∧ L.nonRouting = true ∧ L.generated = false ∧
    (∃ a, L.bgp = some a ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false ∧ a.asPath = #[]) ∧
    ∃ r, N.routers[o]? = some r ∧ ∃ p, r.bgp = some p ∧ ∃ pol,
      p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      Bgp.redistribute r.config p pol .redistribute conn = .ok (some L) := by
  unfold originOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · split at h8
    · rename_i a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h8
      exact ⟨a, ha, h8.1.1, h8.1.2, h8.2⟩
    · cases h8
  · split at h9
    · cases h9
    rename_i r hr
    split at h9
    · cases h9
    rename_i p hp
    split at h9
    · cases h9
    rename_i pol hpol
    split at h9
    · rename_i L' hL
      simp only [beq_iff_eq] at h9
      subst h9
      exact ⟨r, hr, p, hp, pol, hpol, hL⟩
    · cases h9

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem GP_origin {D : Nat → Nat} : ∀ {l : List AsSet}, GP D l → l ≠ [] →
    ∃ s ∈ l, ∃ x ∈ s.asns, D x = 0
  | [], _, h => absurd rfl h
  | [s], ⟨_, hsz, hs, _⟩, _ => by
    have h0 : 0 < s.asns.size := by omega
    exact ⟨s, by simp, s.asns[0], Array.getElem_mem h0, by have := hs _ (Array.getElem_mem h0); simpa using this⟩
  | s :: t :: rest, ⟨_, _, _, hr⟩, _ => by
    obtain ⟨s', hs', x, hx, hd⟩ := GP_origin hr (by simp)
    exact ⟨s', List.mem_cons_of_mem _ hs', x, hx, hd⟩

theorem containsAs_iff (p : AsPath) (asn : Nat) :
    Bgp.AsPath.containsAs p asn = true ↔ ∃ s ∈ p.toList, asn ∈ s.asns := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true', Array.contains_iff_mem,
    Array.mem_toList_iff]

/-- A route at a router at distance `dI`: a BGP route whose AS path is close to the origin. -/
def Good (D : Nat → Nat) (dI : Nat) (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false ∧ GP D a.asPath.toList ∧ dI ≤ a.asPath.size

/-- A route learned over an eBGP session without policies. -/
def Learned (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned

/-- The invariant of router `i`: what its best paths and main-RIB routes for the destination
are. -/
def Inv (N : Network) (D : Nat → Nat) (o : Nat) (conn L : Route) (i : Nat) (x : RouterState) :
    Prop :=
  (∀ r ∈ x.bgpBest, r.network = FatTree.dst →
    Good D (dist N D i) r ∧ (i = o → r = L) ∧ (i ≠ o → Learned r)) ∧
  (∀ r ∈ x.main, r.network = FatTree.dst → (i = o → r = conn) ∧ (i ≠ o → r.isBgpRoute = true))

theorem inv_empty (N : Network) (D : Nat → Nat) (o : Nat) (conn L : Route) (i : Nat) :
    Inv N D o conn L i {} := ⟨by simp, by simp⟩

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

theorem sent_good {dK dI : Nat} {s : Bgp.Session} {a : BgpAttrs} (hgp : GP D a.asPath.toList)
    (hk : dK ≤ a.asPath.size) (hD : D s.remoteAs = dK) (hle : dI ≤ dK + 1) :
    GP D (sentPath s a.asPath).toList ∧ dI ≤ (sentPath s a.asPath).size := by
  refine ⟨?_, by simp [sentPath]; omega⟩
  simp only [sentPath, Array.toList_append, List.cons_append, List.nil_append]
  refine ⟨rfl, rfl, ?_, hgp⟩
  intro x hx
  simp [AsSet.single] at hx
  subst hx
  simp; omega

/-- **The candidates for the destination.** At the origin, its own route; elsewhere, routes
learned from a neighbor's best path for the destination, with the neighbor's AS prepended. -/
theorem cands_dst (hc : netOkB N D o conn L dmax = true) (hD0 : ∀ a, D a = 0 → a = asn N o)
    {i : Nat} (hi : i < N.size) {p : BgpProcess} (hp : N.routers[i].bgp = some p)
    {X : Nat → RouterState} (hX : ∀ k, Inv N D o conn L k (X k)) {cands : Array Route}
    (hcand : N.routers[i].bgpCandidates N.routers p X (X i) (Rib.ofRoutes (X i).main) #[] =
      .ok cands) :
    ∀ y ∈ cands, y.network = FatTree.dst → (i = o → y = L) ∧
      (i ≠ o → Good D (dist N D i) y ∧ Learned y ∧ ∃ l ∈ N.routers[i].bgpLinks,
        ∃ r' ∈ (X l.sender).bgpBest, r'.network = FatTree.dst ∧ ∃ a b, r'.bgp = some a ∧
          y.bgp = some b ∧ b.asPath = sentPath l.session a.asPath ∧
          b.receivedFrom = .ip l.session.remoteIp) := by
  intro y hy hnet
  obtain ⟨hidx, ⟨p', hp', hmp, hagg, hind⟩, hann, _, _, _, _, hexp, _, hlinks, horig, hnorig⟩ :=
    routerOk_spec (netOk_router hc i hi).1
  rw [hp] at hp'; cases hp'
  rcases cands_from hcand hy with ⟨name, mech, hmem, pol, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · -- redistributed
    have hxn : x.network = FatTree.dst := by rw [← redistribute_network hred]; exact hnet
    have hmi := (hX i).2 x hx hxn
    by_cases hio : i = o
    · refine ⟨fun _ => ?_, fun h => absurd hio h⟩
      have hxc := hmi.1 hio
      subst hxc
      rw [hexp] at hmem
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, r0, hr0, p0, hp0, pol0, hpol0, hL⟩ :=
          originOk_spec (netOk_origin hc)
        subst hio
        rw [Array.getElem?_eq_getElem hi] at hr0
        cases hr0
        rw [hp] at hp0; cases hp0
        rw [hpol] at hpol0; cases hpol0
        rw [hred] at hL
        cases hL
        rfl
      · rw [hind] at hpol; simp at hpol
    · have hb := hmi.2 hio
      rw [redistribute_bgpRoute hb] at hred
      cases hred
  · rw [hann] at ha; simp at ha
  · -- learned from a neighbor
    obtain ⟨k', hk', hne, hs, ⟨pk, hpk⟩, hla, hra, hdle, hgen, hadv, _, _⟩ := linkOk_spec (hlinks l hl)
    have hk2 : N.routers[l.sender]? = some k := hk
    rw [hk2] at hk'; cases hk'
    have hsl : l.sender < N.size := by
      rcases Nat.lt_or_ge l.sender N.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none (by simpa using h)] at hk2; cases hk2
    have hkeq : k = N.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hsl] at hk2; cases hk2; rfl
    obtain ⟨_, _, _, _, _, _, _, hexpk, _, _, _, hnorigk⟩ :=
      routerOk_spec (netOk_router hc l.sender hsl).1
    have hebgp : l.session.isEbgp = true := by
      simp only [sessionOkB, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1
    obtain ⟨r', hr', hexr⟩ := exports_from hxs (by rw [hkeq]; exact hexpk)
      (by simp [Bgp.Session.reverse, hebgp]) hgen hx
    have hxnet : x.network = r'.network := (exportRoute_network hexr).1
    have hynet : y.network = x.network := (importRoute_network himp).1
    have hr'net : r'.network = FatTree.dst := by rw [← hxnet, ← hynet]; exact hnet
    obtain ⟨⟨hgen', a, ha, hna, hnx, hgp, hsz⟩, _, hlearn⟩ := (hX l.sender).1 r' hr' hr'net
    obtain ⟨x', hx', hT, hF⟩ := transfer (c' := N.routers[i].config) hs ha hna hnx
    rw [hexr] at hx'; cases hx'
    have hD : D l.session.remoteAs = dist N D l.sender := by rw [hra]; rfl
    cases hcont : Bgp.AsPath.containsAs (sentPath l.session a.asPath) l.session.localAs
    · obtain ⟨y', hy', _, _, hpr, hg, hnr, b, hb, hbp, hbw, hblp, hbc, hbm, hbr⟩ := hF hcont
      rw [himp] at hy'; cases hy'
      by_cases hio : i = o
      · exfalso
        have hko : l.sender ≠ o := by rw [← hio]; exact hne
        have hdk := (hnorigk hko).1
        have hne' : a.asPath.toList ≠ [] := by
          intro h0
          have : a.asPath.size = 0 := by simp [Array.size_eq_length_toList, h0]
          unfold dist at hdk hsz; omega
        obtain ⟨s, hs', z, hz, hz0⟩ := GP_origin hgp hne'
        have hzo := hD0 z hz0
        have : Bgp.AsPath.containsAs (sentPath l.session a.asPath) l.session.localAs = true := by
          rw [containsAs_iff, hla, hio, ← hzo]
          exact ⟨s, by simp [sentPath, hs'], hz⟩
        rw [hcont] at this; cases this
      · refine ⟨fun h => absurd h hio, fun _ => ⟨?_, ?_, ?_⟩⟩
        · refine ⟨by rw [hg]; exact hgen', b, hb, ?_, ?_, ?_⟩
          · simp [CommunitySet.contains, hbc]
          · simp [CommunitySet.contains, hbc]
          · rw [hbp]; exact sent_good hgp hsz hD hdle
        · exact ⟨hpr, hnr, b, hb, hbw, hblp, hbm⟩
        · exact ⟨l, hl, r', hr', hr'net, a, b, ha, hb, hbp, hbr⟩
    · rw [hT hcont] at himp; cases himp
  · simp at ha
  · obtain ⟨g, hg, _⟩ := aggregateRoutes_network hys y hyy
    rw [hagg] at hg; simp at hg

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

/-- A routing route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- What an update makes of the main RIB: the base routes, and the best paths that are
routing routes. -/
def Ready (N : Network) (o : Nat) (conn : Route) (i : Nat) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[i]!.bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (i = o → conn ∈ x.main)

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

theorem states_inv {Y : Fin N.size → RouterState}
    (hY : ∀ k : Fin N.size, Inv N D o conn L k (Y k)) : ∀ k, Inv N D o conn L k (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty N D o conn L k

/-- The parts of an update, for the routers of a network that passes the check. -/
theorem update_parts (hc : netOkB N D o conn L dmax = true) (i : Fin N.size)
    (Y : Fin N.size → RouterState) :
    ∃ p, N.routers[i].bgp = some p ∧ ∃ cands,
      N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y i)
        (Rib.ofRoutes (N.states Y i).main) #[] = .ok cands ∧
      ((N.system.update i Y #[]).bgp, (N.system.update i Y #[]).bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y i).main) (N.states Y i).bgp cands ∧
      (N.system.update i Y #[]).main = mainRib (N.routers[i].base ++
        (N.system.update i Y #[]).bgpBest.filter (!·.nonRouting)) := by
  have hrk : routerOkB N D o conn i N.routers[i] = true := (netOk_router hc i i.isLt).1
  obtain ⟨hidx, ⟨p, hp, hmp, _, _⟩, _, hospf, hisis, hstat, hgen, _⟩ := routerOk_spec hrk
  obtain ⟨st, hstep, hupd⟩ := update_ok N (netOk_step hc) i Y #[] (by simp)
  rw [hupd]
  obtain ⟨ospfRes, isisRes, stat, gens, hos, his, hbgp, hst, hgs, _, _, hmain⟩ := step_parts hstep
  rw [hidx] at hbgp hos his hst hgs
  obtain ⟨cands, hcand, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, cands, hcand, hsel, ?_⟩
  rw [hmain]
  have h1 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hos; rw [hospf] at hos
    simp [pure, Except.pure] at hos; rw [← hos]
  have h2 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at his; rw [hisis] at his
    simp [pure, Except.pure] at his; rw [← his]
  have h3 : stat = #[] := by
    unfold Router.activeStatics at hst; rw [hstat] at hst
    simp [Router.collect, pure, Except.pure] at hst; rw [← hst]
  have h4 : gens = #[] := by
    unfold Router.generated at hgs; rw [hgen] at hgs
    simp [pure, Except.pure] at hgs; rw [← hgs]
  have h5 : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [h1, h2, h3, h4, hp, h5, Array.append_empty]

/-- **Updates keep the invariant**, and leave the router ready. -/
theorem update_inv (hc : netOkB N D o conn L dmax = true) (hD0 : ∀ a, D a = 0 → a = asn N o)
    (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv N D o conn L k (Y k)) :
    Inv N D o conn L i (N.system.update i Y #[]) ∧ Ready N o conn i (N.system.update i Y #[]) := by
  obtain ⟨p, hp, cands, hcand, hsel, hmain⟩ := update_parts hc i Y
  have hcd := cands_dst hc hD0 i.isLt hp (states_inv hY) hcand
  obtain ⟨_, _, _, _, _, _, _, _, hbase, hlinks, horig, hnorig⟩ :=
    routerOk_spec (netOk_router hc i i.isLt).1
  obtain ⟨hcn, hca, hcm, hcnr, hLn, hLnr, hLg, ⟨aL, haL, hLa, hLe, hLp⟩, _⟩ :=
    originOk_spec (netOk_origin hc)
  generalize N.system.update i Y #[] = st at hsel hmain ⊢
  have hbest : ∀ r ∈ st.bgpBest, r.network = FatTree.dst →
      Good D (dist N D i) r ∧ (i.val = o → r = L) ∧ (i.val ≠ o → Learned r) := by
    intro r hr hn
    have hrc : r ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hr))
    obtain ⟨ho, hno⟩ := hcd r hrc hn
    by_cases hio : i.val = o
    · have hrL := ho hio
      subst hrL
      refine ⟨⟨hLg, aL, haL, hLa, hLe, by simp [hLp, GP], ?_⟩, ho, fun h => absurd hio h⟩
      rw [(horig hio).1]; exact Nat.zero_le _
    · obtain ⟨hg, hl, _⟩ := hno hio
      exact ⟨hg, fun h => absurd h hio, fun _ => hl⟩
  refine ⟨⟨hbest, ?_⟩, ?_, ?_⟩
  · intro r hr hn
    rw [hmain] at hr
    have hr' := mem_mainRib hr
    rcases Array.mem_append.mp hr' with hb | hb
    · obtain ⟨hio, hrc⟩ := hbase r hb hn
      exact ⟨fun _ => hrc, fun h => absurd hio h⟩
    · obtain ⟨hb, hnr⟩ := Array.mem_filter.mp hb
      obtain ⟨⟨hg, a, ha, _⟩, hL, hl⟩ := hbest r hb hn
      refine ⟨fun hio => ?_, fun hio => ?_⟩
      · rw [hL hio, hLnr] at hnr; simp at hnr
      · simp [Route.isBgpRoute, ha, hg]
  · intro l hl
    rw [getElem!_pos N.routers i.val i.isLt] at hl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨b, hb, hba, hbm, hbnr, hbnf, hbn⟩, _⟩ :=
      linkOk_spec (hlinks l hl)
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ hb) hbnr hba hbm) hbnf
      b.network.len.isLt hbn
  · intro hio
    rw [hmain]
    exact mem_mainRib_zero (Array.mem_append_left _ (horig hio).2) hcnr hca hcm

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

/-- Locally originated routes keep a route for each network. -/
theorem localBest_nonempty (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  let P (acc : Array Route) (z : Route) : Prop := ∃ y ∈ acc, y.network = z.network
  suffices ∀ (l : List Route) (acc : Array Route) (z : Route), (z ∈ l ∨ P acc z) →
      P (l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc) z from
    this l #[] x (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc z h; simpa using h
  | cons r rest ih =>
    intro acc z h
    simp only [List.foldl_cons]
    apply ih
    -- one step keeps every network and adds `r`'s
    have hstep : ∀ w, (w = r ∨ P acc w) → P (
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) w := by
      intro w hw
      dsimp only
      split
      · rcases hw with rfl | ⟨y, hy, hyn⟩
        · exact ⟨w, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := getElem!_pos acc i hil
        split
        · rcases hw with rfl | ⟨y, hy, hyn⟩
          · exact ⟨w, Array.mem_setIfInBounds hil, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              exact ⟨r, Array.mem_setIfInBounds hil, by rw [← hyn, hpi.1]⟩
            · refine ⟨acc[j], ?_, hyn⟩
              have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
              have := Array.getElem_mem hj'
              rw [Array.getElem_setIfInBounds hj, if_neg hij] at this
              exact this
        · rcases hw with rfl | hw
          · exact ⟨acc[i], Array.getElem_mem hil, hpi.1⟩
          · exact hw
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep z (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (hstep z (Or.inr h))

/-- The ordering of two learned routes for the same prefix by AS-path length. -/
theorem prefCmp_len {D : Nat → Nat} {c s : Route} {ac as_ : BgpAttrs} (hc : c.bgp = some ac)
    (hs : s.bgp = some as_) (hcp : c.protocol = .bgp) (hsp : s.protocol = .bgp)
    (hcw : ac.weight = 0) (hsw : as_.weight = 0) (hcl : ac.localPreference = 100)
    (hsl : as_.localPreference = 100) (hcg : GP D ac.asPath.toList) (hsg : GP D as_.asPath.toList)
    (hlt : as_.asPath.size < ac.asPath.size) : Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 := asPath_length hcg
  have h2 := asPath_length hsg
  simp only [Bgp.prefCmp, hc, hs, Option.getD_some, hcp, hsp, hcw, hsw, hcl, hsl, h1, h2,
    Bgp.cmpLower, Bgp.cmpHigher]
  have h3 : ¬ ac.asPath.size < as_.asPath.size := by omega
  simp [hlt, h3]

/-- A router has a best path for the destination, and all of them have AS paths of its
distance. -/
def Best (N : Network) (D : Nat → Nat) (k : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = FatTree.dst) ∧
  ∀ r ∈ x.bgpBest, r.network = FatTree.dst → ∃ a, r.bgp = some a ∧ a.asPath.size = dist N D k

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

/-- **The origin selects its route** once its main RIB has its connected route. -/
theorem origin_progress (hc : netOkB N D o conn L dmax = true) (hD0 : ∀ a, D a = 0 → a = asn N o)
    (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, Inv N D o conn L k (Y k))
    (hR : conn ∈ (N.states Y o).main) :
    Best N D o (N.system.update ⟨o, netOk_o hc⟩ Y #[]) := by
  have hoN := netOk_o hc
  obtain ⟨p, hp, cands, hcand, hsel, _⟩ := update_parts hc ⟨o, hoN⟩ Y
  obtain ⟨hinv, _⟩ := update_inv hc hD0 ⟨o, hoN⟩ Y hY
  have hrk : routerOkB N D o conn o N.routers[o] = true := (netOk_router hc o hoN).1
  obtain ⟨_, _, _, _, _, _, _, hexp, _, _, horig, _⟩ := routerOk_spec hrk
  obtain ⟨hcn, _, _, _, hLn, _, _, ⟨aL, haL, _, _, hLp⟩, r0, hr0, p0, hp0, pol0, hpol0, hL⟩ :=
    originOk_spec (netOk_origin hc)
  rw [Array.getElem?_eq_getElem hoN] at hr0
  cases hr0
  have hp' : N.routers[o].bgp = some p := hp
  rw [hp'] at hp0; cases hp0
  generalize N.system.update ⟨o, hoN⟩ Y #[] = st at hsel hinv ⊢
  refine ⟨?_, ?_⟩
  · have hcand' := hcand
    unfold Router.bgpCandidates at hcand'
    obtain ⟨originated, horigd, h⟩ := bind_ok hcand'
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if N.routers[(⟨o, hoN⟩ : Fin N.size)].config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
          else [(p.redistributionPolicy, .redistribute)]) := by
      have hexp' : N.routers[(⟨o, hoN⟩ : Fin N.size)].config.exportBgpFromBgpRib = true := hexp
      rw [hexp']; simp
    obtain ⟨zs, hzs⟩ := collect_each horigd hmem
    have hLz : L ∈ zs := by
      simp only [] at hzs
      have hpol' : p.redistributionPolicy.bind N.routers[(⟨o, hoN⟩ : Fin N.size)].config.routingPolicies.find? = some pol0 :=
        hpol0
      rw [hpol'] at hzs
      exact collect_mem hzs (x := conn) (zs := #[L]) (Array.mem_toList_iff.mpr hR)
        (by simp [hL, bind, Except.bind, pure, Except.pure]) (by simp)
    have hLo : L ∈ originated := collect_mem horigd hmem hzs hLz
    obtain ⟨y, hy, hyn⟩ := localBest_nonempty p hLo
    obtain ⟨y', hy', hyk⟩ := evictSameSource_source
      (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy))
    rw [h] at hy'
    have hy'n : y'.network = FatTree.dst := by
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this, hyn, hLn]
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (N.states Y o).main) (old := (N.states Y o).bgp) hy'
    rw [← hsel] at hb
    exact ⟨b, hb, by rw [hbn, hy'n]⟩
  · intro r hr hn
    have hrL := (hinv.1 r hr hn).2.1 rfl
    subst hrL
    exact ⟨aL, haL, by rw [hLp, (horig rfl).1]; rfl⟩

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

/-- **A router one hop further selects routes one AS longer**, once it reads a neighbor one
hop closer to the origin that does. -/
theorem step_progress (hc : netOkB N D o conn L dmax = true) (hD0 : ∀ a, D a = 0 → a = asn N o)
    (i : Fin N.size) (hio : i.val ≠ o)
    (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, Inv N D o conn L k (Y k))
    (hR : Ready N o conn i (N.states Y i)) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hd : dist N D l.sender + 1 = dist N D i) (hB : Best N D l.sender (N.states Y l.sender)) :
    Best N D i (N.system.update i Y #[]) := by
  obtain ⟨p, hp, cands, hcand, hsel, _⟩ := update_parts hc i Y
  have hX := states_inv hY
  have hcd := cands_dst hc hD0 i.isLt hp hX hcand
  have hrk : routerOkB N D o conn i N.routers[i] = true := (netOk_router hc i i.isLt).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hlinks, _, _⟩ := routerOk_spec hrk
  obtain ⟨k, hk, _, hs, ⟨pk, hpk⟩, hla, hra, _, _, hadv, _, hdistinct⟩ := linkOk_spec (hlinks l hl)
  generalize N.system.update i Y #[] = st at hsel ⊢
  -- the neighbor's best path
  obtain ⟨⟨r, hr, hrn⟩, hrall⟩ := hB
  obtain ⟨⟨_, a, ha, hna, hnx, hgp, _⟩, _, _⟩ := (hX l.sender).1 r hr hrn
  obtain ⟨a', ha', hsz⟩ := hrall r hr hrn
  rw [ha] at ha'; cases ha'
  obtain ⟨x, hx, _, hF⟩ := transfer (c' := N.routers[i].config) hs ha hna hnx
  have hebgp : l.session.isEbgp = true := by
    simp only [sessionOkB, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1
  have hcont : Bgp.AsPath.containsAs (sentPath l.session a.asPath) l.session.localAs = false := by
    cases h : Bgp.AsPath.containsAs (sentPath l.session a.asPath) l.session.localAs
    · rfl
    · exfalso
      obtain ⟨s, hs', hm⟩ := (containsAs_iff _ _).mp h
      simp only [sentPath, Array.toList_append, List.cons_append, List.nil_append,
        List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · simp [AsSet.single] at hm
        have : dist N D i = dist N D l.sender := by
          unfold dist; rw [← hla, ← hra, hm]
        omega
      · have := GP_contains hgp (by
          simp only [List.any_eq_true, Bgp.AsSet.contains, Array.contains_iff_mem]
          exact ⟨s, Array.mem_toList_iff.mp (by simpa using hs') |> fun _ => hs', hm⟩)
        rw [hla, Array.length_toList] at this
        unfold dist at hd hsz
        omega
  obtain ⟨y, himp, hyn, hynh, _, _, _, b, hb, hbp, _, _, _, _, hbr⟩ := hF hcont
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcand hl hk
  have hxxs : x ∈ xs := exports_mem' hxs hpk (by simp [Bgp.Session.reverse, hebgp]) hadv hr hx
  have hres : resolvedIn (Rib.ofRoutes (N.states Y i).main) y = true := by
    unfold resolvedIn; rw [hynh]; simp only [Bool.or_eq_true]; right
    exact hR.1 l (by rw [getElem!_pos N.routers i.val i.isLt]; exact hl)
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcand).2 l hl k hk xs hxs x hxxs y himp hres
  have hy'n : y'.network = FatTree.dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hyn, hrn]
  let S : Route → Prop := fun z => ∃ b, z.bgp = some b ∧ b.asPath.size = dist N D i
  have hS : S y' := by
    obtain ⟨_, _, l', hl', r', hr', hr'n, a2, b2, ha2, hb2, hb2p, hb2r⟩ := (hcd y' hy' hy'n).2 hio
    have hrf := congrArg (fun z => z.2.1) hkey
    simp only [sourceKey, hb2, hb, Option.map_some, hbr, hb2r, Option.some.injEq,
      ReceivedFrom.ip.injEq] at hrf
    have hsend := hdistinct l' hl' hrf
    rw [hsend] at hr'
    obtain ⟨a3, ha3, hsz3⟩ := hrall r' hr' hr'n
    have he : a3 = a2 := by rw [ha2] at ha3; exact (Option.some.inj ha3).symm
    rw [he] at hsz3
    refine ⟨b2, hb2, ?_⟩
    rw [hb2p]; simp [sentPath]; omega
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (N.states Y i).main)
    (old := (N.states Y i).bgp) (p := FatTree.dst) (S := S) ⟨y', hy', hy'n, hS⟩ (by
      intro c hc' hcn hnS s hs2 hsn hSs igp arr
      obtain ⟨⟨_, ac, hac, _, _, hcg, hcsz⟩, ⟨hcp, _, ac', hac', hcw, hcl, hcm⟩, _⟩ := (hcd c hc' hcn).2 hio
      obtain ⟨⟨_, as_, has, _, _, hsg, _⟩, ⟨hsp, _, as', has', hsw, hsl, hsm⟩, _⟩ := (hcd s hs2 hsn).2 hio
      rw [hac] at hac'; cases hac'
      rw [has] at has'; cases has'
      obtain ⟨bs, hbs, hbsz⟩ := hSs
      rw [has] at hbs; cases hbs
      have hlt : as_.asPath.size < ac.asPath.size := by
        rcases Nat.lt_or_ge (dist N D i) ac.asPath.size with h | h
        · omega
        · exact absurd ⟨ac, hac, by omega⟩ hnS
      obtain ⟨h1, h2⟩ := prefCmp_len hac has hcp hsp hcw hsw hcl hsl hcg hsg hlt
      exact Bgp.beats_of_prefCmp _ (by simp [has, BgpAttrs.isTrackableLocal, hsm])
        (by simp [hac, BgpAttrs.isTrackableLocal, hcm]) h1 h2 igp arr)
  obtain ⟨bb, hbb, hbbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y i).main) (old := (N.states Y i).bgp) hy'
  refine ⟨⟨bb, by rw [← hsel] at hbb; exact hbb, by rw [hbbn, hy'n]⟩, ?_⟩
  intro z hz hzn
  rw [← hsel] at hdom
  exact hdom z hz hzn

end

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

/-! ## Runs -/

theorem uniform {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ i ∈ l, ∀ t, T ≤ t → P i t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun i t ht => hT i (List.mem_finRange i) t ht⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a rest ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun i hi t ht => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 i hi t (by omega)

theorem fresh_all {n : Nat} {ψ : Schedule n} (hfair : ψ.Fair) (i : Fin n) (t : Nat) :
    ∃ T, ∀ s, T ≤ s → ∀ k, t ≤ ψ.dataTime s i k := by
  obtain ⟨T, hT⟩ := uniform (fun k s => t ≤ ψ.dataTime s i k) (fun k => hfair.2 i k t)
  exact ⟨T, fun s hs k => hT k s hs⟩

theorem run_active {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (s : Nat) (i : Fin n) (h : ψ.active (s + 1) i = true) :
    S.run ψ env X (s + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  rw [System.run]; simp [h]

theorem run_idle {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (s : Nat) (i : Fin n) (h : ψ.active (s + 1) i = false) :
    S.run ψ env X (s + 1) i = S.run ψ env X s i := by
  rw [System.run]; simp [h]

/-- A property that every update of router `i` from time `T` on establishes holds from some
time on, when `i` updates infinitely often. -/
theorem eventually_of_updates {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env)
    (X : S.States) (i : Fin n) (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (Q : S.State → Prop) (T : Nat)
    (h : ∀ s, T ≤ s → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T
  have key : ∀ m, Q (S.run ψ env X (t' + m) i) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨s, hs⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
      rw [Nat.add_zero, hs]
      exact h s (by omega) (hs ▸ hact)
    | succ m ih =>
      rw [← Nat.add_assoc]
      cases ha : ψ.active (t' + m + 1) i
      · rw [run_idle S ψ env X _ i ha]; exact ih
      · exact h _ (by omega) ha
  refine ⟨t', fun t ht => ?_⟩
  have := key (t - t')
  rwa [show t' + (t - t') = t by omega] at this

section
variable {N : Network} {D : Nat → Nat} {o : Nat} {conn L : Route} {dmax : Nat}

theorem states_fin (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  unfold Network.states; simp [i.isLt]

theorem states_nat (Y : Fin N.size → RouterState) (k : Nat) (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; simp [hk]

/-- **Every router eventually selects a route for the destination**, in a network that
passes the check. -/
theorem reach_of_check (hc : netOkB N D o conn L dmax = true) (hD0 : ∀ a, D a = 0 → a = asn N o) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) := by
  intro ψ hfair env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hinv : ∀ t (i : Fin N.size), Inv N D o conn L i (N.system.run ψ env N.init t i) :=
    System.run_invariant_adm N.system (FatTree.Quiet N) (fun i x => Inv N D o conn L i x) N.init
      (fun i => inv_empty N D o conn L i)
      (fun i Y x hx hY => by
        have hx' : x = #[] := hx
        subst hx'
        exact (update_inv hc hD0 i Y hY).1) ψ env henv
  -- every update reads states that satisfy the invariant
  have hupd : ∀ s (i : Fin N.size), ψ.active (s + 1) i = true →
      N.system.run ψ env N.init (s + 1) i = N.system.update i
        (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k) #[] := by
    intro s i ha
    rw [run_active N.system ψ env N.init s i ha, henv']
  -- routers become ready
  obtain ⟨T0, hT0⟩ := uniform (fun i t => Ready N o conn i (N.system.run ψ env N.init t i)) (by
    intro i
    refine eventually_of_updates N.system ψ env N.init i (hfair.1 i) _ 0 fun s _ ha => ?_
    rw [hupd s i ha]
    exact (update_inv hc hD0 i _ fun k => hinv _ k).2)
  -- by distance
  have hlevel : ∀ d, ∃ T, ∀ (i : Fin N.size) t, T ≤ t → dist N D i ≤ d →
      Best N D i (N.system.run ψ env N.init t i) := by
    intro d
    induction d with
    | zero =>
      have hoN := netOk_o hc
      obtain ⟨T1, hT1⟩ := fresh_all hfair ⟨o, hoN⟩ T0
      obtain ⟨T, hT⟩ := eventually_of_updates N.system ψ env N.init ⟨o, hoN⟩ (hfair.1 _)
        (Best N D o) T1 (fun s hs ha => by
          rw [hupd s _ ha]
          refine origin_progress hc hD0 _ (fun k => hinv _ k) ?_
          have := (hT0 ⟨o, hoN⟩ _ (hT1 (s + 1) (by omega) ⟨o, hoN⟩)).2 rfl
          simp only [Network.states, hoN, ↓reduceDIte]
          exact this)
      refine ⟨T, fun i t ht hd => ?_⟩
      have hio : i.val = o := by
        refine Classical.byContradiction fun hne => ?_
        have := ((routerOk_spec (netOk_router hc i i.isLt).1).2.2.2.2.2.2.2.2.2.2.2 hne).1
        omega
      have hi : i = ⟨o, hoN⟩ := Fin.ext hio
      subst hi
      exact hT t ht
    | succ d ih =>
      obtain ⟨Td, hTd⟩ := ih
      obtain ⟨T, hT⟩ := uniform (fun (i : Fin N.size) t => dist N D i ≤ d + 1 →
          Best N D i (N.system.run ψ env N.init t i)) (by
        intro i
        by_cases hle : dist N D i ≤ d
        · exact ⟨Td, fun t ht _ => hTd i t ht hle⟩
        by_cases heq : dist N D i = d + 1
        · have hio : i.val ≠ o := by
            intro h
            have := ((routerOk_spec (netOk_router hc i i.isLt).1).2.2.2.2.2.2.2.2.2.2.1 h).1
            omega
          obtain ⟨l, hl, hld⟩ := ((routerOk_spec (netOk_router hc i i.isLt).1).2.2.2.2.2.2.2.2.2.2.2 hio).2
          obtain ⟨k, hk, _⟩ := linkOk_spec
            ((routerOk_spec (netOk_router hc i i.isLt).1).2.2.2.2.2.2.2.2.2.1 l hl)
          have hsl : l.sender < N.size := by
            rcases Nat.lt_or_ge l.sender N.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none (by simpa using h)] at hk; cases hk
          obtain ⟨T1, hT1⟩ := fresh_all hfair i (max T0 Td)
          obtain ⟨T, hT⟩ := eventually_of_updates N.system ψ env N.init i (hfair.1 i)
            (Best N D i) T1 (fun s hs ha => by
              rw [hupd s _ ha]
              have hl' : l ∈ N.routers[i].bgpLinks := hl
              refine step_progress hc hD0 i hio _ (fun k => hinv _ k) ?_ hl' hld ?_
              · simp only [Network.states, i.isLt, ↓reduceDIte]
                exact hT0 i _ (Nat.le_trans (Nat.le_max_left _ _) (hT1 (s + 1) (by omega) i))
              · simp only [Network.states, hsl, ↓reduceDIte]
                exact hTd ⟨l.sender, hsl⟩ _
                  (Nat.le_trans (Nat.le_max_right _ _) (hT1 (s + 1) (by omega) _)) (by
                    show dist N D l.sender ≤ d; omega))
          exact ⟨T, fun t ht _ => hT t ht⟩
        · exact ⟨0, fun t _ h => absurd h (by omega)⟩)
      exact ⟨T, hT⟩
  obtain ⟨T, hT⟩ := hlevel dmax
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨⟨r, hr, hrn⟩, _⟩ := hT i t ht (netOk_router hc i i.isLt).2
  exact ⟨r, hr, hrn⟩

end

end FatTreeReach
