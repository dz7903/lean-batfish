import experiments.fattree.runs.trial.Ifc
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The CB-graph of a guarded fat tree, for any network that passes the checks

The invariant of router `i` is `KeepsBlockP` for the block of the destination, with the
interface of its role (`Iface`). The converged predicates are `Conn` (the router's main RIB
resolves its neighbors' addresses), `Orig` (edge0_0's main RIB has its connected route to the
destination) and `Sel` (the router selects a route for the destination, one it can pass on).

The facts a network must provide (`Facts`) are Boolean checks on its structure and
configurations, the verification conditions of the two link tables (`fitsTable`,
`deliverTable`, proved by the solver), and edge0_0's redistribution (by the solver).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt
open LeanBatfish.Reasoning Std.WP

/-- The block: the destination. -/
def block : Prefix → Bool := fun p => decide (p = dst)

/-- The interfaces, by router index. -/
def Ps (N : Network) (i : Nat) : Route → Prop := Iface (roleOf N i)

/-- The name of edge0_0's redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- Router `r`'s connected route to the next hop of each of its sessions. -/
def connB (r : Router) (l : BgpLink) : Bool :=
  r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    decide (c.network = Prefix.make l.session.remoteIp c.network.len)

/-- The base routes of edge0_0. -/
def baseE0B (r : Router) : Bool :=
  r.base.all (fun y => outsideB block y.network ||
    (y.bgp.isNone && y.protocol == .connected && !y.generated && y.metric == 0)) &&
  r.base.any (fun c => decide (c.network = dst) && c.admin == 0 && c.metric == 0 &&
    !c.nonRouting && c.bgp.isNone && c.protocol == .connected && !c.generated)

/-- The structural checks on router `r` at position `i`. -/
def routerB (N : Network) (e0 : Nat) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.announcements.isEmpty && r.externalPeers.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) && r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != i &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) && connB r l) &&
  (if roleOf N i == .e0 then
    i == e0 && baseE0B r && (r.bgp.map (·.redistributionPolicy)) == some (some redistName) &&
      (r.bgp.map (·.independentNetworkPolicy)) == some none
   else r.base.all (outsideB block ·.network)) &&
  (tier r.config.hostname != some 0 || roleOf N i == .e0 || roleOf N i == .e)

/-- What a network must provide. -/
structure Facts (N : Network) (e0 : Nat) : Prop where
  step : N.stepCheck = true
  routers : ∀ i (h : i < N.size), routerB N e0 i N.routers[i] = true
  e0lt : e0 < N.size
  e0role : roleOf N e0 = .e0
  redistPol : ((N.routers[e0]'e0lt).config.routingPolicies.find? redistName).isSome = true
  fits : ∀ l ∈ (fitsTable N).links, (fitsTable N).Vc l
  deliver : ∀ l ∈ (deliverTable N).links, (deliverTable N).Vc l
  redist : ∀ (h : e0 < N.size) (p : BgpProcess) (mech : OriginMechanism) (x : Route),
    Iface .e0 x → x.network = dst → x.bgp = none → ∀ pol,
    N.routers[e0].config.routingPolicies.find? redistName = some pol →
    Triple (Bgp.redistribute N.routers[e0].config p pol mech x) True
      (fun o => ∃ y, o = some y ∧ Iface .e0 y) (fun _ => False)

/-! ## The checks, unpacked -/

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = dst := by
  simp [InBlock, block]

/-- What `routerB` says of a router. -/
structure RouterFacts (N : Network) (e0 i : Nat) (r : Router) : Prop where
  index : r.index = i
  ann : r.announcements.isEmpty = true
  ext : r.externalPeers.isEmpty = true
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  generated : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : r.isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : r.isisLocal2.all (outsideB block ·.network) = true
  fromRib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates.isEmpty = true ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ l.sender ≠ i ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    connB r l = true
  e0 : roleOf N i = .e0 → i = e0 ∧ baseE0B r = true ∧
    (r.bgp.map (·.redistributionPolicy)) = some (some redistName) ∧
    (r.bgp.map (·.independentNetworkPolicy)) = some none
  base : roleOf N i ≠ .e0 → r.base.all (outsideB block ·.network) = true
  edge : tier r.config.hostname = some 0 → roleOf N i = .e0 ∨ roleOf N i = .e

theorem routerFacts {N : Network} {e0 i : Nat} {r : Router} (h : routerB N e0 i r = true) :
    RouterFacts N e0 i r := by
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  refine ⟨h1, h2, h3, by simpa using h4, by simpa using h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_,
    ?_, ?_⟩
  · revert h12; cases r.bgp with
    | none => simp
    | some p => intro h12; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h12; exact ⟨p, rfl, h12⟩
  · intro l hl
    have := (Array.all_eq_true'.mp h13) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · intro he
    rw [he] at h14
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h14
    exact ⟨h14.1.1.1, h14.1.1.2, h14.1.2, h14.2⟩
  · intro he
    rw [if_neg he] at h14
    exact h14
  · intro ht
    rcases h15 with (h | h) | h
    · exact absurd ht h
    · exact Or.inl h
    · exact Or.inr h

/-! ## The invariant -/

section
variable {N : Network} {e0 : Nat}

theorem states_inv {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP block (Ps N w) (Y w)) (k : Nat) :
    KeepsBlockP block (Ps N k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem quiet_nh {v : Fin N.size} {x : Input} (hx : Quiet N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  simp only [Quiet] at hx
  subst hx
  simp at ha

theorem cfgOf_eq {k : Router} {u : Nat} (hk : N.routers[u]? = some k) : cfgOf N u = k.config := by
  simp [cfgOf, hk]

theorem iface_bgp {ro : Role} (h : ro ≠ .e0) {x : Route} (hx : Iface ro x) : x.isBgpRoute = true := by
  cases ro with
  | e0 => exact absurd rfl h
  | a0 => exact hx.1
  | c => exact hx.1
  | a => exact hx.1
  | e => exact hx

theorem iface_e0_bgp {x : Route} (hx : Iface .e0 x) (hb : x.bgp.isSome = true) :
    x.isBgpRoute = true := by
  simp [Route.isBgpRoute, hb, hx.1]

/-- The part of the link `l` into router `i`. -/
def specOf (N : Network) (l : BgpLink) (i : Nat) (m : Bool) : LinkSpec (Role × Role × Bool) :=
  { sender := l.sender, receiver := i, session := l.session, main := m
    label := labelOf N l.sender i m }

theorem mem_linksOf {i : Nat} (hi : i < N.size) (hidx : N.routers[i].index = i) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (m : Bool) (hm : m = true → roleOf N l.sender = .e0) :
    specOf N l i m ∈ linksOf N := by
  unfold linksOf
  refine List.mem_flatMap.mpr ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [hidx]
  cases m with
  | false => exact List.mem_cons_self ..
  | true =>
    have := hm rfl
    simp [this, specOf]

variable (H : Facts N e0)
include H

theorem rf (v : Fin N.size) : RouterFacts N e0 v N.routers[v] := routerFacts (H.routers v v.isLt)

/-- What a neighbor sends over a link, imported, stays within the interfaces. -/
theorem send_fits (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) {x : Route} (hx : Ps N l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Ps N v) k l.session.reverse N.routers[v].config l.session x := by
  have hr := rf H v
  have hnet : x.network = dst := inBlock_iff.mp hin
  have hcv : cfgOf N v = N.routers[v].config := cfgOf_eq (by simp)
  have hcu : cfgOf N l.sender = k.config := cfgOf_eq hk
  have vcOf : ∀ m (hm : m = true → roleOf N l.sender = .e0),
      (fitsTable N).Vc (specOf N l v m) :=
    fun m hm => H.fits _ (mem_linksOf v.isLt hr.index hl m hm)
  refine sendFitsP_of_main rfl ?_ ?_
  · cases hxb : x.bgp with
    | none => exact triple_bgp_none hxb
    | some a =>
      have := vcOf false (by simp) x (by simp [fitsTable, hnet]) (by
        show PreF (roleOf N l.sender, roleOf N v, false) x
        cases hro : roleOf N l.sender <;> simp only [PreF] <;> simp_all [Ps])
      simpa [fitsTable, xfer, hcu, hcv, labelOf, Ps, specOf] using this
  · intro hb
    by_cases hro : roleOf N l.sender = .e0
    · have hxi : Iface .e0 x := by simpa [Ps, hro] using hx
      refine ⟨hxi.1, ?_⟩
      have hbn : x.bgp = none := by
        cases hxb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hxb, hxi.1] at hb
      have := vcOf true (fun _ => hro) x (by simp [fitsTable, hnet]) (by
        show PreF (roleOf N l.sender, roleOf N v, true) x
        rw [hro]; exact ⟨hxi, by simp [hbn]⟩)
      simpa [fitsTable, xfer, hcu, hcv, labelOf, Ps, specOf] using this
    · have := iface_bgp hro hx
      rw [this] at hb; cases hb


omit H in
theorem isEmpty_all {α : Type} {xs : Array α} (h : xs.isEmpty = true) (p : α → Bool) :
    xs.all p = true := by
  simp only [Array.isEmpty_iff] at h
  subst h; simp

/-- The conditions of `step_blockP` on router `v`. -/
theorem blockRouter (v : Fin N.size) :
    BlockRouterP N block (Ps N) (fun _ _ _ => False) N.routers[v] := by
  have hr := rf H v
  refine { base := ?_, statics := hr.statics, generated := hr.generated, ospfLocal := hr.ospfLocal,
           isisLocal1 := hr.isisLocal1, isisLocal2 := hr.isisLocal2, ospfOwn := ?_, isisOwn := ?_,
           bgp := ?_ }
  · intro y hy hin
    rw [hr.index]
    by_cases hro : roleOf N v = .e0
    · have hb := (hr.e0 hro).2.1
      simp only [baseE0B, Bool.and_eq_true, Array.all_eq_true'] at hb
      rcases Bool.or_eq_true _ _ ▸ hb.1 y hy with h | h
      · exact absurd hin (outside_of_outsideB h)
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq,
          Bool.not_eq_true'] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        simp only [Ps, hro, Iface, h1, h2, h3]
        simp_all
    · have hb := hr.base hro
      exact absurd hin (outside_of_outsideB ((Array.all_eq_true'.mp hb) y hy))
  · have h : N.routers[(v : Nat)].ospf = none := hr.ospf
    simp [OspfOwnP, h]
  · have h : N.routers[(v : Nat)].isis = none := hr.isis
    simp [IsisOwnP, h]
  obtain ⟨p0, hp0, hagg, _⟩ := hr.bgp
  refine { announcements := isEmpty_all hr.ann _, aggregates := ?_, origination := ?_,
           external := ?_, addPaths := ?_, generated := ?_, send := ?_ }
  · intro p hp
    rw [hp0] at hp; cases hp
    exact isEmpty_all hagg _
  · intro p hp name mech hmem pol hpol x hx hin
    rw [hr.index] at hx ⊢
    by_cases hro : roleOf N v = .e0
    · have hxi : Iface .e0 x := by simpa [Ps, hro] using hx
      cases hxb : x.bgp with
      | some a =>
        rw [redistribute_bgpRoute (iface_e0_bgp hxi (by simp [hxb]))]
        intro y hy; cases hy
      | none =>
        obtain ⟨hv, -, hred, hind⟩ := hr.e0 hro
        rw [hp] at hred hind
        simp only [Option.map_some, Option.some.injEq] at hred hind
        have hname : name = some redistName := by
          simp only [bgpOrigination, hr.fromRib, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
            List.mem_nil_iff, or_false] at hmem
          rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hred
          · rw [hind] at hpol; cases hpol
        subst hname
        have hv' : (v : Nat) = e0 := hv
        have ht := H.redist H.e0lt p mech x hxi (inBlock_iff.mp hin) hxb pol (by
          simpa [hv'] using hpol)
        have hcfg : N.routers[v].config = (N.routers[e0]'H.e0lt).config := by
          simp only [← hv']; rfl
        rw [hcfg]
        intro y hy _
        obtain ⟨o, ho, z, hz, hzi⟩ := of_triple_ok ht
        rw [hy] at ho; cases ho; cases hz
        simpa [Ps, hro] using hzi
    · rw [redistribute_bgpRoute (iface_bgp hro (by simpa [Ps] using hx))]
      intro y hy; cases hy
  · intro ip s hs
    have := hr.ext
    simp only [Array.isEmpty_iff] at this
    intro x hx; exact hx.elim
  · intro l hl k _
    exact (hr.links l hl).2.2.1
  · intro l hl k _
    exact (hr.links l hl).2.2.2.1
  · intro l hl k hk x hx hin
    rw [hr.index]
    exact send_fits H v hl hk hx hin

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w : Fin N.size, KeepsBlockP block (Ps N w) (Y w)) :
    KeepsBlockP block (Ps N v) (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.step v Y x (quiet_nh hx)
  rw [heq]
  have hr := rf H v
  have := step_blockP hst (blockRouter H v) (states_inv hY _) (by
      simp only [Quiet] at hx; subst hx; simp)
    (fun l _ => states_inv hY _) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
  rwa [hr.index] at this


end

/-! ## Facts about one router's update -/

theorem mem_mainRib_of_zero {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A router sends what it originated itself, when it exports from its BGP RIB. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hself : k.config.exportBgpFromBgpRib = true)
    (hrf : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp [hself, hrf, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h
      rw [Policy.process_protocol ho]
      rfl
    · cases h

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp only [hn] at h
        cases hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none =>
          simp only [hpol, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          split <;> simp
        | some pol =>
          simp only [hpol] at h
          obtain ⟨o, ho, h⟩ := bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          split at h
          · cases h
            rw [Policy.process_protocol ho]
            split <;> simp
          · cases h

theorem fold_net (f : Array Route → Route → Array Route)
    (h1 : ∀ acc r z, z ∈ acc → ∃ z' ∈ f acc r, z'.network = z.network)
    (h2 : ∀ acc r, ∃ z' ∈ f acc r, z'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (y : Route),
      (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) → ∃ z ∈ l.foldl f acc, z.network = y.network
  | [], acc, y, h => by
    rcases h with h | h
    · cases h
    · exact h
  | a :: l, acc, y, h => by
    refine fold_net f h1 h2 l (f acc a) y ?_
    rcases h with h | ⟨z, hz, hzn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (h2 acc y)
      · exact Or.inl h
    · obtain ⟨z', hz', hn⟩ := h1 acc a z hz
      exact Or.inr ⟨z', hz', hn.trans hzn⟩

/-- `localBest` keeps a route of each network it is offered. -/
theorem localBest_net (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_net _ ?_ ?_ rs.toList #[] y (Or.inl (Array.mem_toList_iff.mpr hy))
  · intro acc r z hz
    dsimp only
    split
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        rw [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          refine ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          exact hpi.1.symm
        · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
            Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩
      · exact ⟨z, hz, rfl⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · rw [Array.set!_eq_setIfInBounds]
        exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩

/-! ## The converged predicates -/

/-- The router's main RIB resolves the addresses of its neighbors. -/
def Conn (r : Router) (x : RouterState) : Prop :=
  ∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

/-- The main RIB has a connected route to the destination. -/
def Orig (x : RouterState) : Prop :=
  ∃ c ∈ x.main, c.network = dst ∧ c.bgp = none ∧ c.protocol = .connected ∧ c.generated = false ∧
    c.metric = 0

/-- What a router needs of a best path to pass it on: edge0_0 exports its own BGP routes, the
aggregation routers and cores their active ones; edge routers need nothing. -/
def SelKeep : Role → RouterState → Route → Prop
  | .e0, _, b => b.bgp.isSome = true
  | .e, _, _ => True
  | _, x, b => (Rib.ofRoutes x.main).isActive b = true

/-- The router selects a route for the destination, one it can pass on. -/
def Sel (ro : Role) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧ SelKeep ro x b

inductive Pr | conn | orig | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The converged predicates. -/
def Qs (N : Network) (v : Fin N.size) : Pr → RouterState → Prop
  | .conn, x => Conn N.routers[v] x
  | .orig, x => Orig x
  | .sel, x => Sel (roleOf N v) x

section
variable {N : Network} {e0 : Nat} (H : Facts N e0)
include H

theorem conn_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) : Conn N.routers[v] (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.step v Y x (quiet_nh hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have hc := (rf H v |>.links l hl).2.2.2.2
  simp only [connB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at hc
  obtain ⟨j, hj, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hc
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_of_zero ?_ hnr ha hm) hnf (len := _) _ hnet
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Array.getElem_mem hj)))))

theorem orig_update (v : Fin N.size) (hv : roleOf N v = .e0) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) : Orig (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.step v Y x (quiet_nh hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hc := ((rf H v).e0 hv).2.1
  simp only [baseE0B, Bool.and_eq_true, Array.any_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
  obtain ⟨-, j, hj, ⟨⟨⟨⟨⟨⟨hn, ha⟩, hm⟩, hnr⟩, hb⟩, hp⟩, hg⟩⟩ := hc
  refine ⟨_, ?_, hn, hb, hp, hg, hm⟩
  rw [hmain]
  refine mem_mainRib_of_zero ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Array.getElem_mem hj)))))

theorem cand_not_connected (v : Fin N.size) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    (hin : input = #[]) {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p X old oldMain input = .ok cands) {y : Route}
    (hy : y ∈ cands) : y.protocol ≠ .connected := by
  have hr := rf H v
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr'⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, hi⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hr']; decide
  · have := hr.ann
    simp only [Array.isEmpty_iff] at this
    rw [this] at ha; simp at ha
  · exact importRoute_protocol hi
  · subst hin; simp at ha
  · obtain ⟨p0, hp0, hagg, _⟩ := hr.bgp
    rw [hp0] at hp; cases hp
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    simp only [Array.isEmpty_iff] at hagg
    rw [hagg] at ha; simp at ha

theorem sel_e0_update (v : Fin N.size) (hv : roleOf N v = .e0) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w : Fin N.size, KeepsBlockP block (Ps N w) (Y w))
    (ho : Orig (Y v)) : Sel .e0 (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.step v Y x (quiet_nh hx)
  have hinv : KeepsBlockP block (Ps N v) st := heq ▸ inv_update H v Y x hx hY
  rw [heq]
  have hr := rf H v
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _⟩ := hr.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcn, hcb, hcp, hcg, hcmet⟩ := ho
  have hX : N.states Y N.routers[v].index = Y v := by
    rw [hr.index]; simp [Network.states]
  obtain ⟨hv0, -, hred, hind⟩ := hr.e0 hv
  rw [hp] at hred hind
  simp only [Option.map_some, Option.some.injEq] at hred hind
  have hv' : (v : Nat) = e0 := hv0
  have hcfg : N.routers[v].config = (N.routers[e0]'H.e0lt).config := by
    simp only [← hv']; rfl
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp H.redistPol
  have hci : Iface .e0 c := by simp [Iface, hcb, hcp, hcg, hcmet]
  obtain ⟨o, hro, y, rfl, -⟩ := of_triple_ok (H.redist H.e0lt p .redistribute c hci hcn hcb pol hpol)
  rw [← hcfg] at hro hpol
  -- The redistributed route is a candidate.
  have hc' := hc
  unfold Router.bgpCandidates at hc'
  obtain ⟨originated, horig, h⟩ := bind_ok hc'
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  have hmemPol : (some redistName, OriginMechanism.redistribute) ∈
      (if N.routers[v].config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
         (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    rw [hred]; split <;> simp
  obtain ⟨zs, hzs0⟩ := collect_each horig hmemPol
  have hzs := hzs0
  have hpol' : N.routers[(v : Nat)].config.routingPolicies.find? redistName = some pol := hpol
  have hro' : Bgp.redistribute N.routers[(v : Nat)].config p pol .redistribute c = .ok (some y) := hro
  simp only [Option.bind_some, hpol, hpol'] at hzs
  have hyz : y ∈ zs := collect_mem hzs (x := c)
    (Array.mem_toList_iff.mpr (by rw [hX]; exact hcm)) (zs := #[y])
    (by simp [hro, hro', bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hmemPol hzs0 hyz
  obtain ⟨y', hy', hyn'⟩ := localBest_net p hyo
  obtain ⟨y'', hy'', hyk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  rw [h] at hy''
  have hyn'' : y''.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hyn', redistribute_network hro, hcn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy''
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := congrArg Prod.snd hsel
  rw [← hbest] at hb
  refine ⟨b, hb, hbn.trans hyn'', ?_⟩
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hprot := cand_not_connected H v hp (by simp only [Quiet] at hx; exact hx) hc hbc
  have hfit := (Every.ofKeepsP hinv).2.2.1 b hb (inBlock_iff.mpr (hbn.trans hyn''))
  simp only [Ps, hv, Iface] at hfit
  show b.bgp.isSome = true
  revert hfit
  cases b.bgp with
  | none => intro hfit; exact absurd hfit.2.2 hprot
  | some _ => intro _; rfl

omit H in
theorem iface_key {ro : Role} (h0 : ro ≠ .e0) (he : ro ≠ .e) {x : Route} (hx : Iface ro x) :
    x.nonRouting = false ∧ x.admin = 20 ∧ x.metric = 0 := by
  cases ro with
  | e0 => exact absurd rfl h0
  | e => exact absurd rfl he
  | a0 => exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  | c => exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  | a => exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

/-- A best path of a router other than an edge router is active in its main RIB. -/
theorem active_of_best (v : Fin N.size) (h0 : roleOf N v ≠ .e0) (he : roleOf N v ≠ .e)
    (Y : Fin N.size → RouterState) (x : Input) (hY : ∀ w : Fin N.size, KeepsBlockP block (Ps N w) (Y w))
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st)
    (hinv : KeepsBlockP block (Ps N v) st) {b : Route} (hb : b ∈ st.bgpBest)
    (hbn : b.network = dst) : (Rib.ofRoutes st.main).isActive b = true := by
  have hr := rf H v
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter H v) (hr.base h0)
    (states_inv hY _) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
  obtain ⟨p, hp, _, hmulti⟩ := hr.bgp
  rw [hmain]
  apply isActive_mainRib
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmulti]
  have hfits : ∀ y ∈ st.bgpBest, y.network = dst → Iface (roleOf N v) y := fun y hy hyn =>
    (Every.ofKeepsP hinv).2.2.1 y hy (inBlock_iff.mpr hyn)
  have hbk := iface_key h0 he (hfits b hb hbn)
  have hp' : N.routers[v].bgp = some p := hp
  simp only [hp', hexp]
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨?_, by simp [hbk.1]⟩, ?_⟩)
  · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbk.1]⟩)
  · rw [Array.all_eq_true']
    intro y hy
    have hy := (Array.mem_filter.mp hy).1
    rcases Array.mem_append.mp hy with hy | hy
    · have : ¬ y.network = dst := fun h => hoth y hy (inBlock_iff.mpr h)
      simp [hbn, this]
    · have hy := (Array.mem_filter.mp hy).1
      by_cases hyn : y.network = dst
      · have hyk := iface_key h0 he (hfits y hy hyn)
        simp [Rib.morePreferred, Rib.mainPreference, hyk.2.1, hyk.2.2, hbk.2.1, hbk.2.2]
      · simp [hbn, hyn]

/-- **A CB-edge**: a router selects a route for the destination once its neighbor on a link
of the chains does and its main RIB resolves its neighbors. -/
theorem sel_edge (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hlab : chainLabel (labelOf N l.sender v false) = true)
    (hvc : (deliverTable N).Vc (specOf N l v false)) (u : Fin N.size) (hlu : l.sender = u)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w : Fin N.size, KeepsBlockP block (Ps N w) (Y w))
    (hsel : Sel (roleOf N u) (Y u)) (hconn : Conn N.routers[v] (Y v)) :
    Sel (roleOf N v) (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.step v Y x (quiet_nh hx)
  have hinv : KeepsBlockP block (Ps N v) st := heq ▸ inv_update H v Y x hx hY
  rw [heq]
  have hr := rf H v
  have hru := rf H u
  obtain ⟨b, hb, hbn, hkeep⟩ := hsel
  have hbP : Iface (roleOf N u) b := (Every.ofKeepsP (hY u)).2.2.1 b hb (inBlock_iff.mpr hbn)
  rw [hlu] at hlab
  -- The roles along the chains.
  have hrole : (roleOf N u = .e0 ∨ roleOf N u = .a0 ∨ roleOf N u = .c ∨ roleOf N u = .a) ∧
      (roleOf N v = .a0 ∨ roleOf N v = .c ∨ roleOf N v = .a ∨ roleOf N v = .e) := by
    simp only [labelOf] at hlab
    revert hlab
    cases roleOf N u <;> cases roleOf N v <;> simp [chainLabel]
  -- What the link delivers.
  have hpre : PreF (roleOf N l.sender, roleOf N v, false) b := by
    rw [hlu]
    rcases hrole.1 with h | h | h | h <;> rw [h] <;> rw [h] at hbP hkeep
    · exact ⟨hbP, hkeep⟩
    all_goals exact hbP
  have ht := hvc b (by simp [deliverTable, hbn]) (by simpa [deliverTable, specOf, labelOf] using hpre)
  simp only [deliverTable, specOf, xfer] at ht
  obtain ⟨e, he, z, hz, hznh, hzP⟩ := through_of_triple ht
  have hlt := (hr.links l hl).1
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := by simp [hlt]
  rw [cfgOf_eq hk] at he
  rw [cfgOf_eq (k := N.routers[v]) (by simp)] at hz
  -- The candidates of the update.
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _⟩ := hr.bgp
  obtain ⟨cands, hc, hsel'⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hXu : N.states Y l.sender = Y u := by
    simp [Network.states, hlt, hlu]
  have hxs0 := hxs
  rw [hXu] at hxs
  have hku : N.routers[l.sender] = N.routers[u] := by simp only [hlu]; rfl
  obtain ⟨pu, hpu, _, _⟩ := hru.bgp
  have hap := (hr.links l hl).2.2.1
  have hex : e ∈ xs := by
    rcases hrole.1 with h | h | h | h
    · rw [h] at hbP hkeep
      have hbs : ∃ a, b.bgp = some a := Option.isSome_iff_exists.mp hkeep
      obtain ⟨a, ha⟩ := hbs
      have hrf : b.bgp.map (·.receivedFrom) = some .self := by
        simp only [Iface, ha] at hbP
        simp [ha, hbP.2.2.2.1]
      exact exports_mem_self hxs (hku ▸ hpu) hap hb (hku ▸ hru.fromRib) hrf he
    all_goals
      rw [h] at hkeep
      exact exports_mem hxs (hku ▸ hpu) hap hb hkeep he
  have hXv : N.states Y N.routers[v].index = Y v := by
    rw [hr.index]; simp [Network.states]
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, hXv]
    simp [hconn l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e hex z hz hres
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hbn]
  obtain ⟨b', hb', hbn'⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := congrArg Prod.snd hsel'
  rw [← hbest] at hb'
  refine ⟨b', hb', hbn'.trans hyn, ?_⟩
  rcases hrole.2 with h | h | h | h
  all_goals rw [h]
  any_goals exact active_of_best H v (by simp [h]) (by simp [h]) Y x hY hst hinv hb' (hbn'.trans hyn)
  trivial

end

/-! ## The CB-graph -/

/-- Every router resolves its neighbors after one update; edge0_0 has its connected route after
one update, and selects its own route once it has. -/
def roots (N : Network) (e0 : Nat) : List (IndexedCBGraph.Root N.size Pr) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
  (if h : e0 < N.size then
    [{ router := ⟨e0, h⟩, concl := .orig }, { router := ⟨e0, h⟩, own := [.orig], concl := .sel }]
   else [])

/-- One CB-edge per link along which a route travels. -/
def edges (N : Network) : List (IndexedCBGraph.Edge N.size Pr) :=
  (deliverTable N).links.filterMap fun s =>
    if h : s.sender < N.size ∧ s.receiver < N.size then
      some { src := ⟨s.sender, h.1⟩, prem := .sel, dst := ⟨s.receiver, h.2⟩, own := [.conn],
             concl := .sel }
    else none

/-- The predicates the requirement needs: the edge routers select a route. -/
def targets (N : Network) : List (Fin N.size × Pr) :=
  (List.finRange N.size).filterMap fun (v : Fin N.size) =>
    if roleOf N v == .e0 || roleOf N v == .e then some ((v, .sel) : Fin N.size × Pr) else none

section
variable {N : Network} {e0 : Nat} (H : Facts N e0)
include H

theorem linksOf_mem {s : LinkSpec (Role × Role × Bool)} (hs : s ∈ linksOf N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks,
      s = specOf N l v false ∨ s = specOf N l v true := by
  unfold linksOf at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
  have hidx := (rf H ⟨j, hj⟩).index
  refine ⟨⟨j, hj⟩, l, Array.mem_toList_iff.mp hl, ?_⟩
  have hidx' : N.routers[j].index = j := hidx
  rw [hidx'] at hs
  rcases List.mem_cons.mp hs with h | h
  · exact Or.inl h
  · split at h
    · exact Or.inr (List.mem_singleton.mp h)
    · cases h

theorem edges_mem {e : IndexedCBGraph.Edge N.size Pr} (he : e ∈ edges N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ hlt : l.sender < N.size,
      e = { src := ⟨l.sender, hlt⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } ∧
      chainLabel (labelOf N l.sender v false) = true ∧
      (deliverTable N).Vc (specOf N l v false) := by
  unfold edges at he
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp he
  have hs' := hs
  simp only [deliverTable, List.mem_filter] at hs'
  obtain ⟨v, l, hl, hsl⟩ := linksOf_mem H hs'.1
  have hs2 : s = specOf N l v false := by
    rcases hsl with h | h
    · exact h
    · have := hs'.2; rw [h] at this; simp only [specOf, labelOf] at this
      revert this; cases roleOf N l.sender <;> cases roleOf N v <;> simp [chainLabel]
  subst hs2
  split at he
  · rename_i hb
    refine ⟨v, l, hl, hb.1, ?_, ?_, H.deliver _ hs⟩
    · simp only [Option.some.injEq] at he
      rw [← he]
      rfl
    · simpa [specOf] using hs'.2
  · cases he

/-- **The CB-graph.** -/
def graph : SystemCBGraph N.system (Quiet N) Pr ({} : RouterState) where
  Inv v x := KeepsBlockP block (Ps N v) x
  Q := Qs N
  roots := roots N e0
  edges := edges N
  edge_ne e he := by
    obtain ⟨v, l, hl, hlt, rfl, -, -⟩ := edges_mem H he
    intro h
    have := (rf H v |>.links l hl).2.1
    exact this (congrArg Fin.val h)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update H v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact conn_update H v Y x hx
    · rw [dite_cond_eq_true (eq_true H.e0lt)] at hr
      have hrole : roleOf N (⟨e0, H.e0lt⟩ : Fin N.size) = .e0 := H.e0role
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · exact orig_update H _ hrole Y x hx
      · show Sel (roleOf N (⟨e0, H.e0lt⟩ : Fin N.size)) _
        rw [hrole]
        exact sel_e0_update H _ hrole Y x hx hY (hown .orig (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨v, l, hl, hlt, rfl, hlab, hvc⟩ := edges_mem H he
    exact sel_edge H v hl hlab hvc ⟨l.sender, hlt⟩ rfl Y x hx hY hprem (hown .conn (by simp))

/-- **The property, from the checks and a certificate of disjoint chains.** -/
theorem reach_of_facts (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
    (k : Nat) (hk : F.length ≤ k) (cert : Fin N.size × Pr → List IndexedCBGraph.Chain)
    (hcert : ∀ f ∈ targets N, IndexedCBGraph.chainsOk (roots N e0) (edges N) k f.1 f.2 (cert f) = true) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  refine (graph H).eventuallyStable_chains (fun _ => keepsBlockP_empty) (targets N) k cert hcert
    _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    have hedge := (rf H i).edge hi
    have hmem : (i, Pr.sel) ∈ targets N := by
      unfold targets
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange _, ?_⟩
      rcases hedge with h | h <;> simp [h]
    obtain ⟨b, hb, hbn, -⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hlj⟩ := hF _ hij
    have hne : (j : Nat) ≠ i := hlj ▸ (rf H i |>.links l hl).2.1
    refine ⟨?_, ⟨i, j⟩, hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact fun h => hne (congrArg Fin.val h).symm
      · exact fun h => hne (congrArg Fin.val h)
    · rcases hx with rfl | rfl <;> simp [IndexedCBGraph.sameLink]

end

/-! ## From Boolean checks to the facts -/

theorem routers_of_all {N : Network} {e0 : Nat}
    (h : (List.range N.size).all (fun i => routerB N e0 i N.routers[i]!) = true) :
    ∀ i (hi : i < N.size), routerB N e0 i N.routers[i] = true := by
  intro i hi
  simp only [List.all_eq_true, List.mem_range] at h
  have := h i hi
  rwa [getElem!_pos N.routers i hi] at this

/-- The configuration of router `e0` of a snapshot's network is the snapshot's `j`-th one, when
their hostnames agree and are unique. -/
theorem config_of_host {s : Snapshot} {N : Network} (hN : N = Network.ofSnapshot s) {e0 j : Nat}
    (h : e0 < N.size) (hj : j < s.configs.size)
    (hu : uniqueHost s s.configs[j]!.hostname = true)
    (hname : (N.routers[e0]?.map (·.config.hostname)) = some s.configs[j]!.hostname) :
    N.routers[e0].config = s.configs[j]! := by
  subst hN
  rw [getElem!_pos s.configs j hj] at hu hname ⊢
  refine config_eq_of_hostname s (config_mem_of_ofSnapshot s ⟨e0, h⟩) hj hu ?_
  have h' : e0 < (Network.ofSnapshot s).routers.size := h
  simp only [Array.getElem?_eq_getElem h', Option.map_some, Option.some.injEq] at hname
  exact hname

end FatTree.Trial
