import experiments.fattree.runs.trial.Checks

/-!
# The invariant and the CB-graph's verification conditions on one update

The link conditions are hypotheses here (`KeepVc`, `DeliverVc`); `Solution` gives them from
`link_classes`.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Reasoning
open LeanBatfish.Theory Std.WP

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K20.network FatTree.Open.K20.snapshot

/-! ## The checks, unpacked -/

theorem stepCheck_ok : network.stepCheck = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at h
  exact h.1.1.1

theorem originCheck_ok : originCheck = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at h
  exact h.1.1.2

theorem routerCheck_ok (i : Fin network.size) : routerCheck i.val network.routers[i] = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 i.val i.isLt
  rw [Array.getElem?_eq_getElem i.isLt] at this
  exact this

/-- What `routerCheck` says, as propositions. -/
structure RouterFacts (i : Nat) (r : Router) : Prop where
  index : r.index = i
  bgp : ∃ p, r.bgp = some p
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  generated : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : r.isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : r.isisLocal2.all (outsideB block ·.network) = true
  announcements : r.announcements.all (outsideB block ·.network) = true
  aggregates : ∀ p, r.bgp = some p → p.aggregates.all (outsideB block ·.network) = true
  multipath : ∀ p, r.bgp = some p → (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.sender ≠ i ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    ∃ y ∈ r.base, y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false ∧ y.nonForwarding = false ∧
      y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩
  external : ∀ e ∈ r.externalPeers, rejectsNet FatTree.dst r.config e.2 = true
  role : roleOf i = 0 ↔ i = 300
  base : ∀ y ∈ r.base, block y.network = true →
    i = 300 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected ∧ y.admin = 0 ∧
      y.metric = 0 ∧ y.nonRouting = false

theorem routerFacts (i : Fin network.size) : RouterFacts i.val network.routers[i] := by
  have h := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hol⟩, hil⟩, ho⟩, hi⟩, hst⟩, hgen⟩, hoL⟩, hi1⟩, hi2⟩, hann⟩,
    hagg⟩, hlinks⟩, hext⟩, hrole⟩, hbase⟩ := h
  refine ⟨hidx, hbgp, hol, hil, ho, hi, hst, hgen, hoL, hi1, hi2, hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hp] at hagg; simp only [Bool.and_eq_true] at hagg; exact hagg.1
  · intro p hp; rw [hp] at hagg; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hagg
    exact hagg.2
  · intro l hl
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.any_eq_true', beq_iff_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, y, hy, hy'⟩ := this
    try simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hy'
    obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hn⟩ := hy'
    exact ⟨h1, h2, h3, h4, y, hy, ha, hm, hnr, hnf, hn⟩
  · intro e he; exact (Array.all_eq_true'.mp hext) e he
  · rw [Bool.eq_iff_iff] at hrole; simpa using hrole
  · intro y hy hb
    have := (Array.all_eq_true'.mp hbase) y hy
    simp only [outsideB, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end FatTree.Open.K20.Sol

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Reasoning
open LeanBatfish.Theory Std.WP

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K20.network FatTree.Open.K20.snapshot

/-! ## The conditions proved by the solver, as hypotheses -/

/-- What every link keeps (`link_classes`). -/
abbrev KeepVc : Prop := ∀ l ∈ keepTable.links, keepTable.Vc l

/-- What the links of the CB-edges deliver (`link_classes`). -/
abbrev DeliverVc : Prop := ∀ l ∈ deliverTable.links, deliverTable.Vc l

/-- `edge0_0`'s redistribution policy, on its configuration. -/
def origRun (p : BgpProcess) (x : Route) : EvalM (Option Route) :=
  match NameMap.find? (snapshot.configs[300]!).routingPolicies "~BGP_REDISTRIBUTION_POLICY:default~" with
  | some pol => Bgp.redistribute (snapshot.configs[300]!) p pol .redistribute x
  | none => pure none

/-- What `edge0_0` originates from a route of its interface stays in it, with BGP attributes
(`route_vc`). -/
def OrigVc : Prop := ∀ x : Route, x.network = FatTree.dst → IfP 0 x → ∀ p : BgpProcess,
  Triple (origRun p x) True (fun o => ∀ z, o = some z → IfP 0 z ∧ z.bgp.isSome = true)
    (fun _ => True)

/-- `edge0_0` originates a route from its connected route to the destination (`route_vc`). -/
def OrigExists : Prop := ∀ x : Route, x.network = FatTree.dst → x.protocol = .connected →
  x.bgp = none → x.generated = false → ∀ p : BgpProcess,
  Triple (origRun p x) True (fun o => o.isSome = true) (fun _ => False)

/-! ## Basic facts -/

theorem block_iff {p : Prefix} : block p = true ↔ p = FatTree.dst := by
  simp [block]

theorem cfgOf_eq {u : Nat} {k : Router} (h : network.routers[u]? = some k) : cfgOf u = k.config := by
  simp [cfgOf, h]

theorem routers_get? (i : Fin network.size) : network.routers[i.val]? = some network.routers[i] :=
  Array.getElem?_eq_getElem i.isLt

theorem states_eq (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_eq' (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- Every interface but `edge0_0`'s has BGP routes only. -/
theorem isBgp_of_IfP {k : Nat} (hk : k ≠ 0) {r : Route} (h : IfP k r) : r.isBgpRoute = true := by
  obtain ⟨_, h⟩ := h
  match k, hk with
  | 1, _ => exact h.2.2
  | 2, _ => exact h.2.2.2.2
  | 3, _ => exact h.2.2.2.2
  | n + 4, _ => exact h.2.2.2.2

theorem nonRouting_of_IfP {k : Nat} (hk : k ≠ 0) {r : Route} (h : IfP k r) : r.nonRouting = false := by
  obtain ⟨_, h⟩ := h
  match k, hk with
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.2.1
  | 3, _ => exact h.2.2.2.1
  | n + 4, _ => exact h.2.2.2.1

theorem orig_of_IfP {k : Nat} {r : Route} (h : IfP k r) : Orig r := by
  obtain ⟨_, h⟩ := h
  match k with
  | 0 => exact Or.inl h.1
  | 1 => exact Or.inr h.1
  | 2 => exact Or.inr h.2.1
  | 3 => exact Or.inr h.2.1
  | n + 4 => exact Or.inr h.2.1

theorem roleOf_ne {i : Fin network.size} (h : i.val ≠ 300) : roleOf i.val ≠ 0 :=
  fun h0 => h ((routerFacts i).role.mp h0)

/-- The menu: what peers outside the network may announce. Anything. -/
def Menu (_ : Nat) (_ : Ip) (_ : Route) : Prop := True

/-! ## Membership in the tables -/

theorem bgpLinks_get {v : Nat} (hv : v < network.size) :
    (network.routers[v]?.map (·.bgpLinks)).getD #[] = (network.routers[v]'hv).bgpLinks := by
  simp [Array.getElem?_eq_getElem hv]

theorem mem_allLinks {v : Nat} (hv : v < network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v]'hv).bgpLinks) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := (roleOf l.sender, roleOf v, false) } : LinkSpec (Nat × Nat × Bool)) ∈ allLinks ∧
    (roleOf l.sender = 0 →
      ({ sender := l.sender, receiver := v, session := l.session, main := true,
         label := (0, roleOf v, true) } : LinkSpec (Nat × Nat × Bool)) ∈ allLinks) := by
  unfold allLinks
  simp only [List.mem_flatMap, List.mem_range]
  have hl' : l ∈ ((network.routers[v]?.map (·.bgpLinks)).getD #[]).toList := by
    rw [bgpLinks_get hv]; exact Array.mem_toList_iff.mpr hl
  refine ⟨⟨v, hv, l, hl', ?_⟩, fun h0 => ⟨v, hv, l, hl', ?_⟩⟩
  · split <;> simp
  · simp [h0]


/-! ## `edge0_0` -/

theorem h300 : 300 < network.size := by
  have h := originCheck_ok
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- `edge0_0`. -/
def i300 : Fin network.size := ⟨300, h300⟩

structure OriginFacts (r : Router) : Prop where
  hostname : r.config.hostname = snapshot.configs[300]!.hostname
  unique : uniqueHost snapshot snapshot.configs[300]!.hostname = true
  exportRib : r.config.exportBgpFromBgpRib = true
  redist : r.bgp.map (·.redistributionPolicy) = some (some "~BGP_REDISTRIBUTION_POLICY:default~")
  network : r.bgp.map (·.independentNetworkPolicy) = some none
  external : r.externalPeers = #[]
  announcements : r.announcements = #[]
  rejects : ∀ l ∈ r.bgpLinks, rejectsNet FatTree.dst r.config l.session = true
  base : ∃ y ∈ r.base, y.network = FatTree.dst

theorem originFacts : OriginFacts (network.routers[300]'h300) := by
  have h := originCheck_ok
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  rw [Array.getElem?_eq_getElem h300] at h2
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true',
    Array.any_eq_true'] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem cfg300 : (network.routers[300]'h300).config = snapshot.configs[300]! := by
  have hs : 300 < snapshot.configs.size := by
    have h := allCheck_ok
    simp only [allCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  have hmem : (network.routers[300]'h300).config ∈ snapshot.configs := by
    have := config_mem_of_ofSnapshot snapshot (m := fun _ => true)
      ⟨300, by rw [← network_eq]; exact h300⟩
    simpa [← network_eq] using this
  rw [getElem!_pos snapshot.configs 300 hs]
  have hu := originFacts.unique
  have hh := originFacts.hostname
  rw [getElem!_pos snapshot.configs 300 hs] at hu hh
  exact config_eq_of_hostname snapshot hmem hs hu hh

/-- What `edge0_0` originates, from the routes of its interface, stays in it. -/
theorem orig_fits (hov : OrigVc) {p : BgpProcess} (hp : (network.routers[300]'h300).bgp = some p)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination (network.routers[300]'h300).config p) {pol : RoutingPolicy}
    (hpol : name.bind (network.routers[300]'h300).config.routingPolicies.find? = some pol)
    {x : Route} (hx : IfP 0 x) (hxb : InBlock block x) {y : Route}
    (hy : Bgp.redistribute (network.routers[300]'h300).config p pol mech x = .ok (some y)) :
    IfP 0 y ∧ y.bgp.isSome = true := by
  have hf := originFacts
  have hr : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
    have := hf.redist; rw [hp] at this; simpa using this
  have hn : p.independentNetworkPolicy = none := by
    have := hf.network; rw [hp] at this; simpa using this
  simp only [bgpOrigination, hf.exportRib, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hr] at hpol
    simp only [Option.bind_some] at hpol
    have ht := hov x (block_iff.mp hxb) hx p
    rw [cfg300] at hy hpol
    have hrun : origRun p x = .ok (some y) := by
      simp only [origRun]; rw [hpol]; exact hy
    exact of_triple ht hrun y rfl
  · rw [hn] at hpol; simp at hpol

/-! ## The invariant -/

/-- The routes of a link's sender in its interface, imported, fit the receiver's interface. -/
theorem send_fits (hkeep : KeepVc) {v : Nat} (hv : v < network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v]'hv).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hxb : InBlock block x) :
    SendFitsP block (P v) k l.session.reverse (network.routers[v]'hv).config l.session x := by
  have hxn : x.network = FatTree.dst := block_iff.mp hxb
  have hcv : (network.routers[v]'hv).config = cfgOf v := by
    rw [cfgOf_eq (Array.getElem?_eq_getElem hv)]
  rw [hcv]
  obtain ⟨hm1, hm2⟩ := mem_allLinks hv hl
  refine sendFitsP_of_main (cfgOf_eq hk).symm ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have := hkeep _ hm1 x (fun p hp => by cases hp; exact hxn) (by
        simp only [keepTable, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx, by simp [hb]⟩)
      exact this
  · intro hnb
    by_cases h0 : roleOf l.sender = 0
    · refine ⟨?_, ?_⟩
      · have hx' : IfP 0 x := h0 ▸ hx
        exact hx'.2.2.2.2.1
      · exact hkeep _ (hm2 h0) x (fun p hp => by cases hp; exact hxn) (by
          simp only [keepTable, ↓reduceIte]
          exact h0 ▸ hx)
    · rw [isBgp_of_IfP h0 hx] at hnb; cases hnb

theorem blockRouterP (hkeep : KeepVc) (hov : OrigVc) (v : Fin network.size) :
    BlockRouterP network block P Menu network.routers[v] := by
  have hf := routerFacts v
  refine ⟨?_, hf.statics, hf.generated, hf.ospfLocal, hf.isisLocal1, hf.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy hyb
    obtain ⟨h300, hb, hg, hp, -, -, -⟩ := hf.base y hy hyb
    rw [hf.index]
    show IfP (roleOf v.val) y
    rw [hf.role.mpr h300]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, Or.inl hp, hg, ?_⟩
    all_goals simp [Route.communities, Route.asPath, hb, CommunitySet.contains, AsPath.render]
    all_goals rfl
  · unfold OspfOwnP; have h := hf.ospf; rw [Fin.getElem_fin] at h; simp [h]
  · unfold IsisOwnP; have h := hf.isis; rw [Fin.getElem_fin] at h; simp [h]
  · refine ⟨hf.announcements, hf.aggregates, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp name mech hnm pol hpol x hx hxb
      rw [hf.index] at hx ⊢
      by_cases h300 : v.val = 300
      · intro y hy _
        have hv : v = i300 := Fin.ext h300
        subst hv
        have hr0 : roleOf 300 = 0 := (routerFacts i300).role.mpr rfl
        simp only [i300, Fin.getElem_fin] at hp hnm hpol hy hx ⊢
        have hx' : IfP 0 x := by have := hx; unfold P at this; rwa [hr0] at this
        have := (orig_fits hov hp hnm hpol hx' hxb hy).1
        show IfP (roleOf 300) y
        rw [hr0]; exact this
      · intro y hy
        rw [redistribute_bgp (isBgp_of_IfP (roleOf_ne h300) hx)] at hy
        cases hy
    · intro ip s hmem x _ hxb y hy
      exact absurd hy (import_none_of_rejects (hf.external (ip, s) hmem) (block_iff.mp hxb))
    · intro l hl k _
      exact (hf.links l hl).2.2.1
    · intro l hl k _
      exact (hf.links l hl).2.2.2.1
    · intro l hl k hk x hx hxb
      rw [hf.index]
      exact send_fits hkeep v.isLt hl hk hx hxb


/-- The invariant: every router keeps the destination within its interface. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

theorem nextHop_of_open {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, ap, c, m, o, h⟩ := hx a ha
  rw [h]
  simp [announcement, Route.nextHopIp?]

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) {x : Input}
    (hx : Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (nextHop_of_open hx)

theorem inv_update (hkeep : KeepVc) (hov : OrigVc) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  have hf := routerFacts v
  have hold : KeepsBlockP block (P network.routers[v].index)
      (network.states Y network.routers[v].index) := by
    rw [hf.index, states_eq]; exact hY v
  have := step_blockP hst (blockRouterP hkeep hov v) hold (fun _ _ _ => trivial)
    (by intro l hl; rw [hf.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hf.isisLinks] at hl; simp at hl)
    (by
      intro l hl
      have hs := (hf.links l hl).1
      rw [states_eq' Y hs]
      exact hY ⟨l.sender, hs⟩)
  rw [hf.index] at this
  exact this


/-! ## Converged predicates -/

/-- Predicate `false` of router `v`: the next hops of its sessions resolve in its main RIB,
and its connected route to the destination, if any, is in its main RIB. -/
def ConnQ (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ y ∈ network.routers[v].base, y.network = FatTree.dst → y ∈ x.main)

/-- Predicate `true` of router `v`: it selects a route for the destination that it advertises:
originated by itself (`edge0_0`), or active in its main RIB. -/
def SelQ (v : Fin network.size) (x : RouterState) : Prop :=
  if v.val = 300 then
    ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ ∃ a, r.bgp = some a ∧ a.receivedFrom = .self
  else ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ (Rib.ofRoutes x.main).isActive r = true

def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false => ConnQ v
  | true => SelQ v

/-! ## Selection -/

/-- A routing route of the best distance and metric is in the main RIB. -/
theorem mem_mainRib_of_min {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (ha : y.admin = 0) (hm : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro z _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A router sends the export of each best path it keeps (as `exports_mem`, for any reason to
keep it). -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep, ↓reduceIte, he, bind, Except.bind, pure, Except.pure]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-- The main RIB of an update of a router other than `edge0_0` has a route for the destination
that is a best path, as soon as the BGP RIB selects a best path for it. -/
theorem active_of_best (hkeep : KeepVc) (hov : OrigVc) {v : Fin network.size} (hv300 : v.val ≠ 300)
    {Y : Fin network.size → RouterState} {x : Input} {st : RouterState}
    (hY : ∀ w, Inv w (Y w))
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hinv : Inv v st) {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = FatTree.dst) :
    ∃ m ∈ st.bgpBest, m.network = FatTree.dst ∧ (Rib.ofRoutes st.main).isActive m = true := by
  have hf := routerFacts v
  obtain ⟨p, hp⟩ := hf.bgp
  have hbase : network.routers[v].base.all (outsideB block ·.network) = true := by
    refine Array.all_eq_true'.mpr fun y hy => ?_
    cases hyb : block y.network with
    | false => simp [outsideB, hyb]
    | true => exact absurd (hf.base y hy hyb).1 hv300
  have hold : KeepsBlockP block (P network.routers[v].index)
      (network.states Y network.routers[v].index) := by
    rw [hf.index, states_eq]; exact hY v
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP hst (blockRouterP hkeep hov v) hbase hold
    (by intro l hl; rw [hf.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hf.isisLinks] at hl; simp at hl)
  rw [hp] at hmain
  simp only [exposed, hf.multipath p hp, Bool.not_false, ↓reduceIte] at hmain
  have hbnr : b.nonRouting = false := by
    have := (Every.ofKeepsP hinv).2.2.1 b hb (block_iff.mpr hbn)
    exact nonRouting_of_IfP (roleOf_ne hv300) this
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hm' := mem_mainRib hm
  rcases Array.mem_append.mp hm' with hmo | hmf
  · exact absurd (block_iff.mpr hmn) (hothers m hmo)
  · refine ⟨m, (Array.mem_filter.mp hmf).1, hmn, ?_⟩
    rw [hmain]
    exact isActive_mainRib hm

/-- **A CB-edge**: an update of router `v` (not `edge0_0`) that reads, over its session `l`, a
neighbor that advertises a route of its interface the link delivers, and whose own next hops
resolve, selects an active route for the destination. -/
theorem sel_edge (hkeep : KeepVc) (hov : OrigVc) {v : Fin network.size} (hv300 : v.val ≠ 300)
    {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network v x)
    (hY : ∀ w, Inv w (Y w)) (hconn : ConnQ v (Y v)) (hs : l.sender < network.size)
    {r : Route} (hr : r ∈ (Y ⟨l.sender, hs⟩).bgpBest) (hrn : r.network = FatTree.dst)
    (hkr : ∀ p, (network.routers[l.sender]'hs).bgp = some p →
      (l.session.reverse.advertiseInactive ||
      ((network.routers[l.sender]'hs).config.exportBgpFromBgpRib &&
        (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (Y ⟨l.sender, hs⟩).main).isActive r) = true)
    (htr : Triple (transfer (cfgOf l.sender) (cfgOf v.val) l.session r) True
      (Delivered (roleOf v.val) l.session.remoteIp) (fun _ => False)) :
    SelQ v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  unfold SelQ
  rw [if_neg hv300]
  have hf := routerFacts v
  obtain ⟨p, hp⟩ := hf.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some (network.routers[l.sender]'hs) :=
    Array.getElem?_eq_getElem hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [states_eq' Y hs] at hxs
  -- The route the link delivers.
  obtain ⟨o, ho, hdel⟩ := of_triple_ok htr
  obtain ⟨z, rfl⟩ : ∃ z, o = some z := by
    cases o with
    | none => exact absurd hdel id
    | some z => exact ⟨z, rfl⟩
  obtain ⟨hzP, hznh⟩ := hdel
  obtain ⟨e, he, hz⟩ := ok_of_transfer ho
  have hfu := routerFacts ⟨l.sender, hs⟩
  obtain ⟨pu, hpu⟩ := hfu.bgp
  rw [cfgOf_eq hk] at he
  rw [cfgOf_eq (routers_get? v)] at hz
  have hexp : e ∈ xs := exports_mem_keep hxs hpu (hf.links l hl).2.2.1 hr (hkr pu hpu) he
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    rw [hf.index, states_eq]
    unfold resolvedIn
    rw [hznh]
    simp [hconn.1 l hl]
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [states_eq' Y hs]; exact hxs)
    e hexp z hz hres'
  have hyn : y.network = FatTree.dst := by
    have h1 : y.network = z.network := congrArg Prod.fst hyz
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := congrArg Prod.snd hres
  rw [← hbest] at hb
  have hinv : Inv v st := by
    have := inv_update hkeep hov v Y x hx hY
    rwa [heq] at this
  exact active_of_best hkeep hov hv300 hY hst hinv hb (hbn.trans hyn)


/-! ## `edge0_0` originates a route -/

theorem foldl_net {f : Array Route → Route → Array Route}
    (hf : ∀ acc r, (∀ w ∈ acc, ∃ w' ∈ f acc r, w'.network = w.network) ∧
      ∃ w' ∈ f acc r, w'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ x ∈ l, ∃ w ∈ l.foldl f acc, w.network = x.network) ∧
      (∀ w ∈ acc, ∃ w' ∈ l.foldl f acc, w'.network = w.network) := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun x hx => (by simp at hx), fun w hw => ⟨w, hw, rfl⟩⟩
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (f acc a)
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨w', hw', hn⟩ := (hf acc x).2
        obtain ⟨w'', hw'', hn'⟩ := ih2 w' hw'
        exact ⟨w'', hw'', hn'.trans hn⟩
      · exact ih1 x hx
    · obtain ⟨w', hw', hn⟩ := (hf acc a).1 w hw
      obtain ⟨w'', hw'', hn'⟩ := ih2 w' hw'
      exact ⟨w'', hw'', hn'.trans hn⟩

/-- `localBest` keeps a route of each network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_net ?_ rs.toList #[]).1 z (Array.mem_toList_iff.mpr hz)
  intro acc r
  dsimp only
  split
  · exact ⟨fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · rw [Array.set!_eq_setIfInBounds]
      have hlt' : i < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hlt
      refine ⟨fun w hw => ?_, ⟨r, Array.mem_iff_getElem.mpr ⟨i, hlt', Array.getElem_setIfInBounds_self hlt'⟩, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
      by_cases hij : i = j
      · subst hij
        exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, hlt', Array.getElem_setIfInBounds_self hlt'⟩,
          hpi.1.symm⟩
      · have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
        exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, hj', Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩
    · exact ⟨fun w hw => ⟨w, hw, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩


/-- The candidates of `edge0_0`'s BGP RIB for the destination: what it originates, with BGP
attributes, received from itself; and there is one. -/
theorem cands300 (hov : OrigVc) (hoe : OrigExists) {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {p : BgpProcess} {cands : Array Route}
    (hp : (network.routers[300]'h300).bgp = some p)
    (h : (network.routers[300]'h300).bgpCandidates network.routers p X old oldMain input = .ok cands)
    (hold : Every (FitsP block (IfP 0)) old.main)
    (hbase : ∀ y ∈ (network.routers[300]'h300).base, y.network = FatTree.dst → y ∈ old.main) :
    (∀ y ∈ cands, y.network = FatTree.dst → IfP 0 y ∧ y.bgp.isSome = true) ∧
      ∃ y ∈ cands, y.network = FatTree.dst := by
  have hf := originFacts
  have hfr := routerFacts i300
  simp only [i300, Fin.getElem_fin] at hfr
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨fun y hy hyn => ?_, ?_⟩
  · have hy := mem_evictSameSource hy
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · -- Originated.
      obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i pol hpol
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        have hred := mem_ret_toArray hws hy
        have hxn : x.network = FatTree.dst := (redistribute_network hred).symm.trans hyn
        have hxP := hold x (Array.mem_toList_iff.mp hx) (block_iff.mpr hxn)
        exact orig_fits hov hp (by simpa [bgpOrigination] using hnm) hpol hxP
          (block_iff.mpr hxn) hred
    · have hy := (Array.mem_filter.mp hy).1
      simp only [Array.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
        rw [hf.announcements] at ha; simp at ha
      · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
        have hl := Array.mem_toList_iff.mp hl
        split at hzs
        · obtain ⟨xs, _, hzs⟩ := bind_ok hzs
          obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hzs hy
          have himp := mem_ret_toArray hws hy
          have hxn : x.network = FatTree.dst := (importRoute_network himp).1.symm.trans hyn
          exact absurd himp (import_none_of_rejects (hf.rejects l hl) hxn)
        · simp [throw, throwThe, MonadExceptOf.throw] at hzs
      · obtain ⟨⟨ip, x⟩, _, zs, hzs, hy⟩ := mem_collect hextl hy
        simp only [hf.external] at hzs
        simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network haggs y hy
      have := Array.all_eq_true'.mp (hfr.aggregates p hp) a ha
      simp only [outsideB, Bool.not_eq_true'] at this
      rw [← hnet, hyn] at this
      simp [block] at this
  · -- The route originated from the connected route.
    obtain ⟨y0, hy0, hy0n⟩ := hf.base
    obtain ⟨-, hb0, hg0, hp0, -, -, -⟩ := hfr.base y0 hy0 (block_iff.mpr hy0n)
    obtain ⟨o, ho, hos⟩ := of_triple_ok (hoe y0 hy0n hp0 hb0 hg0 p)
    unfold origRun at ho
    rw [← cfg300] at ho
    split at ho
    · rename_i pol hpol
      obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hos
      have hzn : z.network = FatTree.dst := (redistribute_network ho).trans hy0n
      have hr : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
        have := hf.redist; rw [hp] at this; simpa using this
      have hmemPol : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
          (if (network.routers[300]'h300).config.exportBgpFromBgpRib = true then
            [(p.redistributionPolicy, OriginMechanism.redistribute),
              (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
        simp [hf.exportRib]
      obtain ⟨ws, hws⟩ := collect_each horig hmemPol
      have hws' := hws
      simp only [hr, Option.bind_some, hpol] at hws'
      have hzw : z ∈ ws := collect_mem hws' (x := y0) (Array.mem_toList_iff.mpr (hbase y0 hy0 hy0n))
        (zs := #[z]) (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
      have hzo : z ∈ originated := collect_mem horig hmemPol hws hzw
      obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hzo
      obtain ⟨y, hy, hyk⟩ := evictSameSource_source (rs := localBest p originated ++
        (announced ++ received ++ external).filter (fun x => match x.nextHop with
          | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
          | _ => true) ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hw))
      exact ⟨y, hy, (congrArg Prod.fst hyk).trans (hwn.trans hzn)⟩
    · simp [pure, Except.pure] at ho; subst ho; simp at hos


/-- **The CB-root of `edge0_0`**: once its connected route is in its main RIB, it selects the
route it originates. -/
theorem sel_root (hkeep : KeepVc) (hov : OrigVc) (hoe : OrigExists)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network i300 x)
    (hY : ∀ w, Inv w (Y w)) (hconn : ConnQ i300 (Y i300)) :
    SelQ i300 (network.system.update i300 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq i300 Y hx
  rw [heq]
  unfold SelQ
  rw [if_pos (show i300.val = 300 from rfl)]
  have hfr := routerFacts i300
  obtain ⟨p, hp⟩ := hfr.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hr0 : roleOf 300 = 0 := hfr.role.mpr rfl
  have hold : Every (FitsP block (IfP 0))
      (network.states Y network.routers[i300].index).main := by
    rw [hfr.index, states_eq]
    have := (Every.ofKeepsP (hY i300)).1
    intro y hy hyb
    have h := this y hy hyb
    unfold P at h
    simp only [i300] at h
    rwa [hr0] at h
  have hbase : ∀ y ∈ (network.routers[300]'h300).base, y.network = FatTree.dst →
      y ∈ (network.states Y network.routers[i300].index).main := by
    rw [hfr.index, states_eq]
    exact hconn.2
  obtain ⟨hall, y, hy, hyn⟩ := cands300 hov hoe hp hcands hold hbase
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[i300].index).main)
    (old := (network.states Y network.routers[i300].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[i300].index).main)
      (network.states Y network.routers[i300].index).bgp cands).2 := congrArg Prod.snd hres
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  obtain ⟨hbP, hbs⟩ := hall b hbc (hbn.trans hyn)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbs
  exact ⟨b, hbest ▸ hb, hbn.trans hyn, a, ha, hbP.2.2.2.2.2 a ha⟩

/-- **The CB-roots of the next hops**: after any update, the next hops of a router's sessions
resolve, and its connected routes are in its main RIB. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) : ConnQ v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf := routerFacts v
  have hbm : ∀ y ∈ network.routers[v].base, y.nonRouting = false → y.admin = 0 →
      y.metric = 0 → y ∈ st.main := by
    intro y hy hnr ha hm
    rw [hmain]
    exact mem_mainRib_of_min (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr ha hm
  refine ⟨fun l hl => ?_, fun y hy hyn => ?_⟩
  · obtain ⟨-, -, -, -, y, hy, ha, hm, hnr, hnf, hn⟩ := hf.links l hl
    have hym := hbm y hy hnr ha hm
    rw [hmain] at hym ⊢
    exact resolvable_mainRib hym hnf (by decide) hn
  · obtain ⟨-, -, -, -, ha, hm, hnr⟩ := hf.base y hy (block_iff.mpr hyn)
    exact hbm y hy hnr ha hm


/-! ## The CB-graph -/

theorem allLinks_inv {s : LinkSpec (Nat × Nat × Bool)} (h : s ∈ allLinks) :
    ∃ v, ∃ hv : v < network.size, ∃ bl ∈ (network.routers[v]'hv).bgpLinks,
      s.sender = bl.sender ∧ s.receiver = v ∧ s.session = bl.session ∧
      (s.main = false → s.label = (roleOf bl.sender, roleOf v, false)) := by
  unfold allLinks at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨v, hv, bl, hbl, hs⟩ := h
  rw [bgpLinks_get hv] at hbl
  refine ⟨v, hv, bl, Array.mem_toList_iff.mp hbl, ?_⟩
  split at hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp
    · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; simp

theorem size_pos : 0 < network.size := Nat.lt_of_le_of_lt (Nat.zero_le _) h300

/-- A router, by its position. -/
def toFin (n : Nat) : Fin network.size := ⟨n % network.size, Nat.mod_lt _ size_pos⟩

theorem toFin_val {n : Nat} (h : n < network.size) : (toFin n).val = n := Nat.mod_eq_of_lt h

open IndexedCBGraph in
/-- The CB-roots: the next hops of every router, and the route `edge0_0` originates. -/
def roots : List (Root network.size Bool) :=
  { router := i300, own := [false], concl := true } ::
    (List.finRange network.size).map fun v => { router := v, concl := false }

open IndexedCBGraph in
/-- The CB-edges: over the links of `deliverTable`, a router selects a route once its neighbor
does and its own next hops resolve. -/
def edges : List (Edge network.size Bool) :=
  deliverLinks.map fun l =>
    { src := toFin l.sender, prem := true, dst := toFin l.receiver, own := [false], concl := true }

theorem edge_inv {e : IndexedCBGraph.Edge network.size Bool} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ bl ∈ network.routers[v].bgpLinks, ∃ hs : bl.sender < network.size,
      e.src = ⟨bl.sender, hs⟩ ∧ e.dst = v ∧ e.prem = true ∧ e.own = [false] ∧ e.concl = true ∧
      v.val ≠ 300 ∧ ∃ l ∈ deliverTable.links, l.sender = bl.sender ∧ l.receiver = v.val ∧
        l.session = bl.session ∧ l.main = false ∧ l.label = (roleOf bl.sender, roleOf v.val, false) := by
  unfold edges at he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
  have hl' := hl
  unfold deliverLinks at hl
  obtain ⟨hla, hlf⟩ := List.mem_filter.mp hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlf
  obtain ⟨v, hv, bl, hbl, hsend, hrecv, hsess, hlab⟩ := allLinks_inv hla
  have hs := ((routerFacts ⟨v, hv⟩).links bl hbl).1
  have hlab := hlab hlf.1
  refine ⟨⟨v, hv⟩, bl, hbl, hs, ?_, ?_, rfl, rfl, rfl, ?_, l, hl', hsend, hrecv, hsess, hlf.1, hlab⟩
  · ext; simp only [hsend]; exact toFin_val hs
  · ext; simp only [hrecv]; exact toFin_val hv
  · intro h300'
    have h0 : roleOf v = 0 := ((routerFacts ⟨v, hv⟩).role).mpr h300'
    have hcb := hlf.2
    rw [hlab, h0] at hcb
    simp [cbLabel] at hcb

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def graph (hkeep : KeepVc) (hdel : DeliverVc) (hov : OrigVc) (hoe : OrigExists) :
    SystemCBGraph network.system (Open network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, bl, hbl, hs, hsrc, hdst, -⟩ := edge_inv he
    rw [hsrc, hdst]
    intro h
    exact ((routerFacts v).links bl hbl).2.1 (congrArg Fin.val h)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hkeep hov v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact sel_root hkeep hov hoe Y x hx hY (hown false (by simp))
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact conn_update v Y x hx
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, bl, hbl, hs, hesrc, hedst, hprem, howne, hconcl, hv300, l, hl, hls, hlr, hlss,
      hlm, hlab⟩ := edge_inv he
    rw [hconcl, hedst]
    rw [hedst, howne] at hown
    rw [hesrc, hprem] at hsrc
    have hconn : ConnQ v (Y v) := hown false (by simp)
    have hsel : SelQ ⟨bl.sender, hs⟩ (Y ⟨bl.sender, hs⟩) := hsrc
    -- The link's condition.
    have hvc := hdel l hl
    unfold LinkTable.Vc at hvc
    rw [hlab, hls, hlr, hlss, hlm] at hvc
    simp only [deliverTable, xfer] at hvc
    rw [hedst] at hx
    unfold SelQ at hsel
    split at hsel
    · rename_i h0
      obtain ⟨r, hr, hrn, a, ha, hrf⟩ := hsel
      have h0' : bl.sender = 300 := h0
      have hrole : roleOf bl.sender = 0 := by rw [h0']; exact (routerFacts i300).role.mpr rfl
      have hrP : IfP 0 r := by
        have : IfP (roleOf bl.sender) r :=
          (Every.ofKeepsP (hY ⟨bl.sender, hs⟩)).2.2.1 r hr (block_iff.mpr hrn)
        rwa [hrole] at this
      refine sel_edge hkeep hov hv300 hbl Y x hx hY hconn hs hr hrn ?_ ?_
      · intro p _
        have hcfg : (network.routers[bl.sender]'hs).config.exportBgpFromBgpRib = true := by
          have := originFacts.exportRib
          simp only [h0']
          exact this
        simp [hcfg, ha, hrf]
      · have := hvc r (fun q hq => by cases hq; exact hrn)
          ⟨by rw [hrole]; exact hrP, by simp [ha]⟩
        exact this
    · rename_i h0
      obtain ⟨r, hr, hrn, hact⟩ := hsel
      have hrP : IfP (roleOf bl.sender) r :=
        (Every.ofKeepsP (hY ⟨bl.sender, hs⟩)).2.2.1 r hr (block_iff.mpr hrn)
      have hne : roleOf bl.sender ≠ 0 := roleOf_ne (i := ⟨bl.sender, hs⟩) h0
      refine sel_edge hkeep hov hv300 hbl Y x hx hY hconn hs hr hrn ?_ ?_
      · intro p _
        simp [hact]
      · have hb : r.bgp.isSome = true := by
          have := isBgp_of_IfP hne hrP
          simp only [Route.isBgpRoute, Bool.and_eq_true] at this
          exact this.1
        exact hvc r (fun q hq => by cases hq; exact hrn) ⟨hrP, hb⟩


/-! ## Targets, chains and the property -/

/-- The edge routers, whose selection the property asks for. -/
def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter fun v => tier (hostOf network v) == some 0).map (·, true)

/-- The chain certificates, found by search (only `chainsOk` is trusted). -/
def cert (f : Fin network.size × Bool) : List IndexedCBGraph.Chain :=
  IndexedCBGraph.findChains roots edges 10 f.1 f.2

/-- Every edge router ends ten link-disjoint chains. -/
theorem certs_ok : (targets.all fun f => IndexedCBGraph.chainsOk roots edges 9 f.1 f.2 (cert f)) = true := by
  native_decide

theorem parse_orig : Regex.parse "(^| )4200000200$" = .ok reOrig :=
  parse_of_parsesTo (by native_decide)

theorem fromOrigin_of_orig {r : Route} (h : Orig r) : FromOrigin r := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨reOrig, parse_orig, h⟩

theorem link_ne {i j : Fin network.size} (h : Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  intro hij
  subst hij
  exact ((routerFacts i).links l hl).2.1 hs

theorem reach_of_vcs (hkeep : KeepVc) (hdel : DeliverVc) (hov : OrigVc) (hoe : OrigExists)
    (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  refine (graph hkeep hdel hov hoe).eventuallyStable_chains (X := network.init)
    (fun _ => keepsBlockP_empty) targets 9 cert ?_ _ ?_ (bothWays network F) F hk ?_
  · intro f hf
    exact List.all_eq_true.mp certs_ok f hf
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hsel => ?_⟩
    · have hmem : (i, true) ∈ targets := by
        unfold targets
        refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
        unfold IsEdge at hi
        simp [hi]
      have hq : SelQ i (Y i) := hQ _ hmem
      unfold SelQ at hq
      split at hq
      · obtain ⟨r, hr, hrn, -⟩ := hq; exact ⟨r, hr, hrn⟩
      · obtain ⟨r, hr, hrn, -⟩ := hq; exact ⟨r, hr, hrn⟩
    · obtain ⟨hr, hrn⟩ := hsel
      have := (Every.ofKeepsP (hY i)).2.2.1 r hr (block_iff.mpr hrn)
      exact fromOrigin_of_orig (orig_of_IfP this)
  · intro x hx
    unfold bothWays at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    have hne := link_ne (hF (i, j) hij)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩

end FatTree.Open.K20.Sol
