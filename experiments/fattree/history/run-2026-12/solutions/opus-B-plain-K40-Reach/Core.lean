import experiments.fattree.runs.trial.Export

/-!
# One router's update under the policy `plain`

From the checks of `allChecks`: where the candidates of a router's BGP RIB for the destination
come from (`cand_dst`), that updates keep the invariant (`inv_update`), and the verification
conditions of the CB-roots and CB-edges.
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## The checks, unpacked -/

/-- What `linkOkB` says about a session. -/
structure LinkFacts (N : Network) (P : Params) (v : Fin N.size) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ v.val
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  tri : P.dist v ≤ P.dist l.sender + 1
  asLocal : P.asDist l.session.localAs = P.dist v
  asLocal0 : P.dist v = 0 → l.session.localAs = P.asO
  asRemote : P.asDist l.session.remoteAs = P.dist l.sender
  asRemote0 : P.dist l.sender = 0 → l.session.remoteAs = P.asO
  uniq : ∀ l' ∈ N.routers[v].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
    l'.sender = l.sender
  conn : ∃ c ∈ N.routers[v].base, c.nonRouting = false ∧
    c.network = Prefix.make l.session.remoteIp c.network.len
  exp : exportOkB N.routers[l.sender] l.session.reverse = true

theorem asOk {P : Params} {a d : Nat} (h : asOkB P a d = true) :
    P.asDist a = d ∧ (d = 0 → a = P.asO) := by
  simp only [asOkB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, fun hd => (h.2.resolve_left (by omega))⟩

theorem linkFacts {N : Network} {P : Params} {v : Fin N.size} {l : BgpLink}
    (h : linkOkB N P v l = true) : LinkFacts N P v l := by
  simp only [linkOkB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq,
    Array.any_eq_true', Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hne⟩, heb⟩, himp⟩, htri⟩, hal⟩, har⟩, huniq⟩, hconn⟩, hexp⟩ := h
  have hal := asOk hal
  have har := asOk har
  refine ⟨hlt, hne, heb, himp, htri, hal.1, hal.2, har.1, har.2, ?_, ?_, ?_⟩
  · intro l' hl' hip
    rcases huniq l' hl' with h | h
    · exact absurd hip h
    · exact h
  · obtain ⟨c, hc, hnr, hn⟩ := hconn
    exact ⟨c, hc, hnr, hn⟩
  · simp only [Array.getElem?_eq_getElem hlt] at hexp
    exact hexp

/-- What `routerOkB` says about a router. -/
structure RouterFacts (N : Network) (P : Params) (v : Fin N.size) : Prop where
  index : N.routers[v].index = v.val
  fwd : fwdRouterB N.routers[v] = true
  bgp : ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates = #[]
  ann : N.routers[v].announcements = #[]
  rib : N.routers[v].config.exportBgpFromBgpRib = true
  stat : N.routers[v].conditionalStatics = #[]
  gen : N.routers[v].vrf.generatedRoutes = #[]
  isis : N.routers[v].isis = none
  ospf : N.routers[v].ospf = none
  base : ∀ y ∈ N.routers[v].base, y.network = dst → v.val = P.o ∧ y = P.oRoute
  links : ∀ l ∈ N.routers[v].bgpLinks, LinkFacts N P v l
  origin : v.val = P.o → P.dist v = 0 ∧ P.oRoute ∈ N.routers[v].base ∧
    P.oRoute.nonRouting = false ∧ P.oRoute.admin = 0 ∧ P.oRoute.metric = 0 ∧
    P.oRoute.network = dst ∧ redistOkB N.routers[v] P.oRoute = true ∧
    redistSomeB N.routers[v] P.oRoute = true
  other : v.val ≠ P.o → P.dist v ≠ 0 ∧
    ∃ l ∈ N.routers[v].bgpLinks, l.sender = P.parent v ∧ P.dist v = P.dist l.sender + 1

theorem routerFacts {N : Network} {P : Params} {v : Fin N.size} (h : routerOkB N P v = true) :
    RouterFacts N P v := by
  unfold routerOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hfwd⟩, hbgp⟩, hann⟩, hrib⟩, hstat⟩, hgen⟩, hisis⟩, hospf⟩, hbase⟩,
    hlinks⟩, hlast⟩ := h
  refine ⟨hidx, hfwd, ?_, hann, hrib, hstat, hgen, hisis, hospf, ?_, fun l hl => linkFacts (hlinks l hl),
    ?_, ?_⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hbgp
      exact ⟨p, hp, hbgp.1, hbgp.2⟩
    · cases hbgp
  · intro y hy hyn
    rcases hbase y hy with h | h
    · exact absurd hyn h
    · exact h
  · intro ho
    simp only [ho, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Array.contains_iff_mem] at hlast
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hlast
    exact ⟨ho ▸ h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro ho
    simp only [ho, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true',
      beq_iff_eq] at hlast
    obtain ⟨h1, l, hl, h2, h3⟩ := hlast
    exact ⟨h1, l, hl, h2, h3⟩

/-! ## Where candidates come from -/

/-- `bgpCandidates_from`, with the redistribution policy named. -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ nm ∈ policiesOf r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) ∨
    (∃ a ∈ r.announcements, Bgp.announcementRoute r.config p a = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) ∨
    (∃ a ∈ input, ∃ e, r.externalPeers.find? (·.1 == a.1) = some e ∧
      Bgp.importRoute r.config e.2 a.2 = .ok (some y)) ∨
    (∃ ys, Bgp.aggregateRoutes r.config p
      (if r.config.generateBgpAggregatesFromMainRib then old.main
        else exposed (Bgp.ribSettings p) old.bgp old.bgpBest) oldMain = .ok ys ∧ y ∈ ys) := by
  rcases bgpCandidates_from h hy with h1 | h2
  · -- Redo the first case with the policy's name.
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
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i pol hpol
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact ⟨(name, mech), hnm, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
    · right
      -- Not originated: one of the other four cases.
      have hy' := (Array.mem_filter.mp hy).1
      simp only [Array.mem_append] at hy'
      rcases hy' with (hy' | hy') | hy'
      · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy'
        exact Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩
      · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy'
        have hl := Array.mem_toList_iff.mp hl
        split at hzs
        · rename_i k hk
          obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
          obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
          exact Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
            mem_ret_toArray hws hy⟩)
        · simp [throw, throwThe, MonadExceptOf.throw] at hzs
      · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy'
        simp only [] at hzs
        split at hzs
        · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
        · rename_i ip' s he'
          exact Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
            mem_ret_toArray hzs hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))
  · exact Or.inr h2

/-! ## Helpers -/

theorem valid_nil (P : Params) : ValidPath P #[] := fun i h => by simp at h

theorem valid_cons {P : Params} {p : AsPath} {a : Nat} (hp : ValidPath P p)
    (ha : P.asDist a ≤ p.size) (ha0 : P.asDist a = 0 → a = P.asO) :
    ValidPath P (#[AsSet.single a] ++ p) := by
  intro i hi
  simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hi
  cases i with
  | zero => exact ⟨a, by simp, by simp; omega, ha0⟩
  | succ i =>
    obtain ⟨b, hb, hb1, hb2⟩ := hp i (by omega)
    refine ⟨b, ?_, by simp; omega, hb2⟩
    rw [Array.getElem_append_right (by simp)]
    simpa using hb

theorem length_of_valid {P : Params} {p : AsPath} (hp : ValidPath P p) :
    AsPath.length p = p.size := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  obtain ⟨a, ha, _⟩ := hp i hi
  simp [ha, AsSet.single]

theorem containsAs_iff {p : AsPath} {asn : Nat} :
    Bgp.AsPath.containsAs p asn = true ↔
      ∃ i, ∃ h : i < p.size, Bgp.AsSet.contains p[i] asn = true := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_true]

theorem contains_single {a asn : Nat} :
    Bgp.AsSet.contains (AsSet.single a) asn = true ↔ a = asn := by
  simp [Bgp.AsSet.contains, AsSet.single, eq_comm]

/-- One step of `localBest` keeps a route of every network it had, and one of the network
of the route it adds. -/
theorem localBest_step {p : BgpProcess} (r : Route) (acc : Array Route) (n : Prefix)
    (hn : (∃ y ∈ acc, y.network = n) ∨ r.network = n) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = n := by
  dsimp only
  split
  · rcases hn with ⟨y, hy, hyn⟩ | hn
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · exact ⟨r, by simp, hn⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hmem : r ∈ acc.set! i r := by
      rw [Array.set!_eq_setIfInBounds]
      exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
    split
    · rcases hn with ⟨y, hy, hyn⟩ | hn
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        rw [Array.set!_eq_setIfInBounds]
        refine ⟨(acc.setIfInBounds i r)[j]'(by simp [hj]), Array.getElem_mem _, ?_⟩
        rw [Array.getElem_setIfInBounds]
        split
        · rename_i hij; subst hij; rw [← hyn, hpi.1]
        · exact hyn
      · exact ⟨r, hmem, hn⟩
    · rcases hn with h | hn
      · exact h
      · exact ⟨acc[i], Array.getElem_mem hlt, by rw [hpi.1, hn]⟩

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons r rs ih =>
    intro acc h
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (localBest_step x acc _ (Or.inr rfl)))
      · exact ih _ (Or.inl h)
    · exact ih _ (Or.inr (localBest_step r acc _ (Or.inl h)))

/-- The main RIB keeps a routing route of distance 0 and metric 0. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem containsAs_cons {a asn : Nat} {p : AsPath} :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ p) asn = true ↔
      a = asn ∨ Bgp.AsPath.containsAs p asn = true := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_append, Bool.or_eq_true]
  have : (#[AsSet.single a].any fun s => Bgp.AsSet.contains s asn) = true ↔ a = asn := by
    simp [Bgp.AsSet.contains, AsSet.single]; exact eq_comm
  rw [this]

end FatTree.PlainReach
