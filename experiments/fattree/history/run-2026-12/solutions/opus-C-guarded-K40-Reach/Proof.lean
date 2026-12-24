import experiments.fattree.runs.trial.Defs

/-!
# Every router selects a route for the destination: the CB-graph, for any network

The proof for one network (`reach_of`) takes as hypotheses

* checks of the topology and of configuration literals (`Checks`), decided by computation;
* the verification conditions of the BGP links (`(linkTable N).Vc`), proved by the solver with
  `link_classes`;
* the two conditions on `edge0_0`'s redistribution into BGP (`OrigKeeps`, `OrigSome`), proved
  by the solver with `route_vc`.

The CB-graph (`graph`) has three predicates per router (`Idx`): `conn`, the addresses of its
BGP neighbors resolve in its main RIB; `orig`, its main RIB holds a connected route for the
destination (only asked of `edge0_0`); `sel`, it selects a BGP route for the destination
within its interface. Its invariant is `KeepsBlockP` with the interfaces of `Defs`.
-/

namespace FatTree.GuardedProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open IndexedCBGraph Std.WP

/-! ## Generic facts -/

/-- A route with the least key of the main RIB, `(0, 0)`, is kept. -/
theorem mem_mainRib_of_key0 {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A triple with a weaker postcondition and any condition on errors. -/
theorem triple_weak {α : Type} {x : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) (hQR : ∀ a, Q a → R a) : Triple x True R (fun _ => True) := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => trivial

theorem foldl_keeps_network (f : Array Route → Route → Array Route)
    (hf : ∀ acc a w, (w = a ∨ ∃ y ∈ acc, y.network = w.network) →
      ∃ y ∈ f acc a, y.network = w.network) :
    ∀ (l : List Route) (acc : Array Route) (z : Route),
      (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) → ∃ y ∈ l.foldl f acc, y.network = z.network
  | [], acc, z, hz => by
    rcases hz with hz | hz
    · cases hz
    · simpa using hz
  | a :: as, acc, z, hz => by
    simp only [List.foldl_cons]
    apply foldl_keeps_network f hf as
    rcases hz with hz | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (hf acc z z (Or.inl rfl))
      · exact Or.inl hz
    · exact Or.inr (hf acc a z (Or.inr ⟨y, hy, hyz⟩))

theorem triple_mono2 {α : Type} {x : EvalM α} {Q R : α → Prop} {E E' : String → Prop}
    (ht : Triple x True Q E) (hQR : ∀ a, Q a → R a) (hE : ∀ m, E m → E' m) :
    Triple x True R E' := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps_network _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a w hw
  dsimp only
  split
  · rcases hw with rfl | ⟨y, hy, hyw⟩
    · exact ⟨w, Array.mem_push_self, rfl⟩
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyw⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rcases hw with rfl | ⟨y, hy, hyw⟩
      · refine ⟨w, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.mem_iff_getElem]
        exact ⟨i, by simpa using hlt, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : j = i
        · subst hji
          refine ⟨a, ?_, by rw [← hyw, hpi.1]⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by simp⟩
        · refine ⟨acc[j], ?_, hyw⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          refine ⟨j, by simpa using hj, ?_⟩
          rw [Array.getElem_setIfInBounds_ne]; omega
    · rcases hw with rfl | ⟨y, hy, hyw⟩
      · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
      · exact ⟨y, hy, hyw⟩

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The block, the interfaces and the predicates -/

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

theorem net_of_inBlock {x : Route} (h : InBlock blk x) : x.network = FatTree.dst := by
  simpa [InBlock, blk] using h

variable (N : Network)

/-- The routes for the destination router `i` may hold: its interface, and at `edge0_0` the
routes of its main RIB without BGP attributes (its connected route). -/
def PI (i : Nat) (r : Route) : Prop :=
  (kindOf N i = .e00 ∧ r.bgp = none ∧ r.generated = false) ∨ Iface (kindOf N i) r

/-- A connected route for the destination, which `edge0_0` redistributes. -/
def OrigOk (c : Route) : Prop :=
  c.network = FatTree.dst ∧ c.bgp = none ∧ c.protocol = .connected ∧ c.generated = false

inductive Idx where
  | conn | orig | sel
  deriving DecidableEq, Hashable, Repr

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ c ∈ x.main, OrigOk c
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ Iface (kindOf N v) r

/-! ## The checks of the topology and the configurations -/

abbrev outside (p : Prefix) : Bool := outsideB blk p

/-- The checks on one router (`i` is its position). -/
def routerCheck (k : Nat) (i : Nat) (r : Router) : Bool :=
  r.index == i && kindOf N i != .other && (kindOf N i != .e00 || i == k) &&
  r.ospf.isNone && r.isis.isNone &&
  r.base.all (fun y => outside y.network || (kindOf N i == .e00 && y.bgp.isNone && !y.generated)) &&
  r.conditionalStatics.all (outside ·.network) &&
  r.vrf.generatedRoutes.all (outside ·.network) &&
  r.ospfLocal.all (outside ·.network) && r.isisLocal1.all (outside ·.network) &&
  r.isisLocal2.all (outside ·.network) &&
  r.announcements.all (outside ·.network) && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.all (outside ·.network)
    | none => false) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outside ·.network) &&
    r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp c.network.len))

/-- The checks of the network: every router's, and `edge0_0`'s connected route. -/
def Checks (k : Nat) : Bool :=
  N.stepCheck &&
  (List.range N.size).all (fun i => match N.routers[i]? with
    | some r => routerCheck N k i r
    | none => false) &&
  kindOf N k == .e00 &&
  (match N.routers[k]? with
    | some r => r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting &&
        decide (c.network = FatTree.dst) && c.bgp.isNone && c.protocol == .connected &&
        !c.generated)
    | none => false)

/-- Router `k` (a definition, so that statements about one router of a large network do not
make the elaborator evaluate the network). -/
def routerAt (k : Fin N.size) : Router := N.routers[k]

theorem routerAt_eq (k : Fin N.size) : N.routers[k] = routerAt N k := rfl

/-- `edge0_0`'s redistribution keeps its routes within its interface. -/
def OrigKeeps (k : Fin N.size) : Prop :=
  ∀ p, N.routers[k].bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[k].config p →
    ∀ pol, name.bind N.routers[k].config.routingPolicies.find? = some pol → ∀ x : Route,
    x.bgp = none → x.network = FatTree.dst →
    Triple (Bgp.redistribute N.routers[k].config p pol mech x) True
      (fun o => ∀ z, o = some z → Iface .e00 z) (fun _ => True)

/-- `edge0_0` redistributes its connected route for the destination. -/
def OrigSome (k : Fin N.size) : Prop :=
  ∀ p, N.routers[k].bgp = some p →
    ∃ pol, p.redistributionPolicy.bind N.routers[k].config.routingPolicies.find? = some pol ∧
    ∀ x : Route, OrigOk x →
    Triple (Bgp.redistribute N.routers[k].config p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False)

/-! ## Facts from the checks -/

section Facts

variable {N} {k : Fin N.size} (hc : Checks N k = true)
include hc

theorem checks_step : N.stepCheck = true := by
  simp only [Checks, Bool.and_eq_true] at hc; exact hc.1.1.1

theorem checks_router (v : Fin N.size) : routerCheck N k v N.routers[v] = true := by
  simp only [Checks, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have := hc.1.1.2 v v.isLt
  simpa [Fin.getElem?_fin, v.isLt] using this

theorem checks_kind : kindOf N k = .e00 := by
  simp only [Checks, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2

theorem checks_conn : ∃ c ∈ N.routers[k].base, c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧
    OrigOk c := by
  simp only [Checks, Bool.and_eq_true] at hc
  have h := hc.2
  rw [show N.routers[k.val]? = some N.routers[k] from by simp] at h
  simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨i, hi, ⟨⟨⟨⟨⟨⟨ha, hm⟩, hn⟩, hd⟩, hb⟩, hp⟩, hg⟩⟩ := h
  exact ⟨_, Array.getElem_mem hi, ha, hm, hn, hd, hb, hp, hg⟩

variable (v : Fin N.size)

theorem checks_parts : N.routers[v].index = v ∧ kindOf N v ≠ .other ∧ (kindOf N v = .e00 → v = k) ∧
    N.routers[v].ospf = none ∧ N.routers[v].isis = none ∧
    N.routers[v].base.all (fun y => outside y.network ||
      (kindOf N v == .e00 && y.bgp.isNone && !y.generated)) = true ∧
    N.routers[v].conditionalStatics.all (outsideB blk ·.network) = true ∧
    N.routers[v].vrf.generatedRoutes.all (outsideB blk ·.network) = true ∧
    N.routers[v].ospfLocal.all (outsideB blk ·.network) = true ∧
    N.routers[v].isisLocal1.all (outsideB blk ·.network) = true ∧
    N.routers[v].isisLocal2.all (outsideB blk ·.network) = true ∧
    N.routers[v].announcements.all (outsideB blk ·.network) = true ∧
    N.routers[v].externalPeers = #[] ∧
    (∃ p, N.routers[v].bgp = some p ∧ p.aggregates.all (outsideB blk ·.network) = true) ∧
    ∀ l ∈ N.routers[v].bgpLinks, l.sender < N.size ∧ l.sender ≠ v ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
      ∃ c ∈ N.routers[v].base, c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧
        c.nonForwarding = false ∧ c.network = Prefix.make l.session.remoteIp c.network.len := by
  have h := checks_router hc v
  simp only [routerCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, ?_, by simpa using h4, by simpa using h5, h6, h7, h8,
    h9, h10, h11, h12, by simpa using h13, ?_, ?_⟩
  · intro he
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h3
    rcases h3 with h3 | h3
    · exact absurd he h3
    · exact Fin.ext h3
  · revert h14
    cases N.routers[v].bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, h⟩
  · intro l hl
    have := Array.all_eq_true'.mp h15 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.any_eq_true', beq_iff_eq] at this
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, c, hc, ⟨⟨⟨⟨ha, hm⟩, hn⟩, hf⟩, hnet⟩⟩ := this
    exact ⟨h1, h2, h3, h4, h5, c, hc, ha, hm, hn, hf, hnet⟩

end Facts

/-! ## The invariant -/

section Invariant

variable {N} {k : Fin N.size} (hc : Checks N k = true)
  (htab : ∀ l ∈ (linkTable N).links, (linkTable N).Vc l)
  (horig : OrigKeeps N k)

theorem spec_mem {r : Router} (hr : r ∈ N.routers) {l : BgpLink} (hl : l ∈ r.bgpLinks) :
    specOf N r l false ∈ (linkTable N).links := by
  simp only [linkTable, List.mem_flatMap, Array.mem_toList_iff]
  exact ⟨r, hr, l, hl, List.mem_cons_self⟩

theorem spec_mem_main {r : Router} (hr : r ∈ N.routers) {l : BgpLink} (hl : l ∈ r.bgpLinks)
    (he : kindOf N l.sender = .e00) : specOf N r l true ∈ (linkTable N).links := by
  simp only [linkTable, List.mem_flatMap, Array.mem_toList_iff]
  exact ⟨r, hr, l, hl, by simp [he]⟩

theorem cfg_of {i : Nat} {r : Router} (h : N.routers[i]? = some r) : (linkTable N).cfg i = r.config := by
  simp [linkTable, h]

/-- What a postcondition of the table promises of every route. -/
theorem post_iface {l : Label} {ip : Ip} {o : Option Route} (h : LPost l ip o) :
    ∀ z, o = some z → Iface l.2.1 z := by
  unfold LPost at h
  split at h
  · obtain ⟨z, rfl, hz, -⟩ := h
    intro z' hz'; cases hz'; exact hz
  · exact h

include hc htab in
/-- What a neighbor sends of the routes it may hold, imported, is within the interface. -/
theorem send_iface (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {kr : Router}
    (hk : N.routers[l.sender]? = some kr) {x : Route} (hx : PI N l.sender x) (hb : InBlock blk x) :
    SendFitsP blk (Iface (kindOf N v)) kr l.session.reverse N.routers[v].config l.session x := by
  have hidx := (checks_parts hc v).1
  have hnet := net_of_inBlock hb
  have hr : N.routers[v] ∈ N.routers := Array.getElem_mem _
  have hcfgv : (linkTable N).cfg (N.routers[v]).index = N.routers[v].config := by
    rw [hidx]; exact cfg_of (by simp)
  have hvc := htab _ (spec_mem hr hl)
  simp only [LinkTable.Vc, specOf, hidx] at hvc
  rcases hx with ⟨he, hbn, hg⟩ | hx
  · refine sendFitsP_of_main rfl ?_ ?_
    · exact triple_bgp_none hbn
    · intro _
      refine ⟨hg, ?_⟩
      have hvm := htab _ (spec_mem_main hr hl he)
      simp only [LinkTable.Vc, specOf, hidx] at hvm
      have ht := hvm x (by simp [linkTable, hnet]) (by simp [linkTable, LPre, hbn, hg])
      rw [cfg_of hk] at ht
      have hcv : (linkTable N).cfg v = N.routers[v].config := by
        rw [← hidx]; exact hcfgv
      rw [hcv] at ht
      exact triple_weak ht fun o h => post_iface (l := (kindOf N l.sender, kindOf N v, true)) (ip := l.session.remoteIp) h
  · have ht := hvc x (by simp [linkTable, hnet]) (by simpa [linkTable, LPre] using hx)
    rw [cfg_of hk] at ht
    have hcv : (linkTable N).cfg v = N.routers[v].config := by
      rw [← hidx]; exact hcfgv
    rw [hcv] at ht
    obtain ⟨hgen, a, ha, -⟩ := hx
    exact sendFitsP_of_bgp rfl (isBgp_of (Q := fun _ => True) hgen ⟨a, ha, trivial⟩)
      (triple_weak ht fun o h => post_iface (show LPost _ _ o from h))

include hc horig in
/-- Redistribution gives routes within the interface. -/
theorem orig_iface (v : Fin N.size) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination N.routers[v].config p) {pol : RoutingPolicy}
    (hpol : name.bind N.routers[v].config.routingPolicies.find? = some pol) {x : Route}
    (hx : PI N v x) (hb : InBlock blk x) :
    FitsOptP blk (Iface (kindOf N v)) (Bgp.redistribute N.routers[v].config p pol mech x) := by
  rcases hx with ⟨he, hbn, hg⟩ | hx
  · have hvk := (checks_parts hc v).2.2.1 he
    subst hvk
    rw [he]
    exact fitsOptP_of_triple (horig p hp name mech hm pol hpol x hbn (net_of_inBlock hb))
  · obtain ⟨hgen, a, ha, -⟩ := hx
    rw [redistribute_bgp (isBgp_of (Q := fun _ => True) hgen ⟨a, ha, trivial⟩)]
    intro y hy; cases hy

theorem states_keeps {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP blk (PI N w) (Y w)) (j : Nat) :
    KeepsBlockP blk (PI N j) (N.states Y j) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem fitsP_mono {P P' : Route → Prop} (h : ∀ z, P z → P' z) {e : EvalM (Option Route)}
    (he : FitsOptP blk P e) : FitsOptP blk P' e :=
  fun y hy hin => h y (he y hy hin)

include hc htab horig in
theorem blockRouter (v : Fin N.size) :
    BlockRouterP N blk (PI N) (fun _ _ _ => False) N.routers[v] := by
  obtain ⟨hidx, -, -, hospf, hisis, hbase, hst, hgen, hol, hi1, hi2, hann, hext, ⟨p, hp, hagg⟩,
    hlinks⟩ := checks_parts hc v
  refine ⟨?_, hst, hgen, hol, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    have := Array.all_eq_true'.mp hbase y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨he, hbn⟩, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [hidx]; exact Or.inl ⟨he, hbn, hg⟩
  · unfold OspfOwnP; split <;> simp_all
  · unfold IsisOwnP; split <;> simp_all
  · refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'; rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hm pol hpol x hx hb
      rw [hidx] at hx ⊢
      refine fitsP_mono (fun z hz => Or.inr hz) (orig_iface hc horig v hp' hm hpol hx hb)
    · intro ip s hs; rw [hext] at hs; simp at hs
    · intro l hl _ _; exact (hlinks l hl).2.2.1
    · intro l hl _ _; exact (hlinks l hl).2.2.2.2.1
    · intro l hl kr hk x hx hb
      rw [hidx]
      exact (send_iface hc htab v hl hk hx hb).mono fun z hz => Or.inr hz

include hc htab horig in
/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w : Fin N.size, KeepsBlockP blk (PI N w) (Y w)) :
    KeepsBlockP blk (PI N v) (N.system.update v Y x) := by
  have hx' : x = #[] := hx
  obtain ⟨st, hst, heq⟩ := update_ok N (checks_step hc) v Y x (by simp [hx'])
  rw [heq]
  have hidx := (checks_parts hc v).1
  have := step_blockP hst (blockRouter hc htab horig v) (states_keeps hY _)
    (by intro a ha; simp [hx'] at ha) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  rwa [hidx] at this

end Invariant

/-! ## Selection -/

section Selection

variable {N} {k : Fin N.size} (hc : Checks N k = true)
  (htab : ∀ l ∈ (linkTable N).links, (linkTable N).Vc l)
  (horig : OrigKeeps N k)

include hc htab horig in
/-- **The candidates of a router's BGP RIB for the destination are within its interface.** -/
theorem cands_iface (v : Fin N.size) {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP blk (PI N w) (Y w)) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {old : RouterState} {oldMain : Rib}
    (hold : KeepsBlockP blk (PI N v) old) {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands) :
    Every (FitsP blk (Iface (kindOf N v))) cands := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hann, hext, ⟨p', hp', hagg⟩, hlinks⟩ := checks_parts hc v
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := PI N v) (Pk := PI N) (M := fun _ _ => False) h hann hagg
    (fun name mech hm pol hpol x hx hb => orig_iface hc horig v hp hm hpol hx hb) ?_
    (fun l hl _ _ => (hlinks l hl).2.2.1) (fun l hl _ _ => (hlinks l hl).2.2.2.2.1)
    (fun l hl kr hk x hx hb => send_iface hc htab v hl hk hx hb) (Every.ofKeepsP hold).1
    (by intro a ha; simp at ha) (fun l _ => (Every.ofKeepsP (states_keeps hY _)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY _)).2.2.1)
  intro ip s hs; rw [hext] at hs; simp at hs

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v = Y v := by
  simp [Network.states, v.isLt]

include hc htab horig in
/-- A router whose BGP RIB has a candidate for the destination selects a route for it. -/
theorem sel_of_cand (v : Fin N.size) {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP blk (PI N w) (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    (hcand : ∀ p, N.routers[v].bgp = some p → ∀ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands → ∃ y ∈ cands, y.network = FatTree.dst) :
    Q N v .sel st := by
  have hidx := (checks_parts hc v).1
  obtain ⟨p, hp, -⟩ := (checks_parts hc v).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y, hy, hyn⟩ := hcand p hp cands hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd heq
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hnet : b.network = FatTree.dst := hbn.trans hyn
  refine ⟨b, hbest ▸ hb, hnet, ?_⟩
  exact cands_iface hc htab horig v hY hp (by rw [← states_val Y v]; exact states_keeps hY _)
    hcands b hbc (by simp [InBlock, blk, hnet])

/-- The route `edge0_0` redistributes is a candidate. -/
theorem cands_of_orig {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain #[] = .ok cands) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol) {c z : Route}
    (hcm : c ∈ old.main) (hz : Bgp.redistribute r.config p pol .redistribute c = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hzin : z ∈ zs := collect_mem hzs' (x := c) (zs := #[z]) (Array.mem_toList_iff.mpr hcm)
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem hzs hzin
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hy1n]

end Selection

/-! ## The CB-graph -/

section Graph

/-- The CB-roots: every router reaches `conn` by itself, `edge0_0` reaches `orig` by itself,
and `sel` once it holds `orig`. -/
def roots (k : Fin N.size) : List (Root N.size Idx) :=
  { router := k, concl := .orig } :: { router := k, own := [.orig], concl := .sel } ::
    (List.finRange N.size).map fun v => { router := v, concl := .conn }

/-- The CB-edges into router `v`: from each neighbor along the links that pass a selected
route on. -/
def edgesAt (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if deliv (kindOf N l.sender, kindOf N v) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edges : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesAt N)

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      deliv (kindOf N l.sender, kindOf N v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, edgesAt, List.mem_filterMap,
    Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      exact ⟨v, l, hl, h, hd, (Option.some.inj he).symm⟩
    · cases he
  · cases he

/-- The certificate check: every router's `sel` ends a chain from a CB-root. -/
def chainsCheck (k : Fin N.size) : Bool :=
  let S := Search.make (roots N k) (edges N)
  (List.finRange N.size).all fun v =>
    chainsOk (roots N k) (edges N) 0 v .sel (S.findChains 1 v .sel)

variable {N} {k : Fin N.size} (hc : Checks N k = true)
  (htab : ∀ l ∈ (linkTable N).links, (linkTable N).Vc l)
  (horig : OrigKeeps N k) (hsome : OrigSome N k)

include hc in
theorem step_of (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok N (checks_step hc) v Y #[] (by simp)

include hc in
theorem conn_step (v : Fin N.size) {Y : Fin N.size → RouterState} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N v .conn st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  obtain ⟨c, hcb, ha, hm, hn, hf, hnet⟩ := ((checks_parts hc v).2.2.2.2.2.2.2.2.2.2.2.2.2.2 l hl).2.2.2.2.2
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_of_key0 ?_ hn ha hm) hf c.network.len.isLt hnet
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hcb))))

include hc in
theorem orig_step {Y : Fin N.size → RouterState} {st : RouterState}
    (hst : N.routers[k].step N.routers (N.states Y) #[] = .ok st) : Q N k .orig st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨c, hcb, ha, hm, hn, ho⟩ := checks_conn hc
  refine ⟨c, ?_, ho⟩
  rw [hmain]
  refine mem_mainRib_of_key0 ?_ hn ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hcb))))

/-- The CB-graph. -/
def graph : SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv v x := KeepsBlockP blk (PI N v) x
  Q := Q N
  roots := roots N k
  edges := edges N
  edge_ne e he := by
    obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edges N he
    intro heq
    exact ((checks_parts hc v).2.2.2.2.2.2.2.2.2.2.2.2.2.2 l hl).2.1 (congrArg Fin.val heq)
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hc htab horig v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | rfl | ⟨v, rfl⟩
    · obtain ⟨st, hst, heq⟩ := step_of hc k Y x hx
      rw [heq]; exact orig_step hc hst
    · obtain ⟨st, hst, heq⟩ := step_of hc k Y x hx
      rw [heq]
      obtain ⟨c, hcm, hco⟩ : Q N k .orig (Y k) := hown .orig (by simp)
      refine sel_of_cand hc htab horig k hY hst ?_
      intro p hp cands hcands
      obtain ⟨pol, hpol, ht⟩ := hsome p hp
      obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (ht c hco)
      obtain ⟨y, hy, hyn⟩ := cands_of_orig hcands hpol hcm ho
      exact ⟨y, hy, hyn.trans hz⟩
    · obtain ⟨st, hst, heq⟩ := step_of hc v Y x hx
      rw [heq]; exact conn_step hc v hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edges N he
    obtain ⟨st, hst, heq⟩ := step_of hc v Y x hx
    rw [heq]
    have hconn : Q N v .conn (Y v) := hown .conn (by simp)
    obtain ⟨rr, hrr, hrn, hri⟩ : Q N ⟨l.sender, h⟩ .sel (Y ⟨l.sender, h⟩) := hsrc
    refine sel_of_cand hc htab horig v hY hst ?_
    intro p hp cands hcands
    have hlk := (checks_parts hc v).2.2.2.2.2.2.2.2.2.2.2.2.2.2 l hl
    have hk : N.routers[l.sender]? = some N.routers[l.sender] := by simp [h]
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    have hsx : N.states Y l.sender = Y ⟨l.sender, h⟩ := states_val Y ⟨l.sender, h⟩
    have hxs' := hxs
    rw [hsx] at hxs'
    -- The link's verification condition: the transfer delivers a route.
    have hidx := (checks_parts hc v).1
    have hr : N.routers[v] ∈ N.routers := Array.getElem_mem _
    have hvc := htab _ (spec_mem hr hl)
    simp only [LinkTable.Vc, specOf, hidx] at hvc
    have ht := hvc rr (by simp [linkTable, hrn]) (by simpa [linkTable, LPre] using hri)
    rw [cfg_of hk, show (linkTable N).cfg v = N.routers[v].config from cfg_of (by simp)] at ht
    have ht' : Triple (transfer N.routers[l.sender].config N.routers[v].config l.session rr) True
        (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp) (fun _ => False) := by
      refine triple_mono2 ht ?_ ?_
      · intro o ho
        have ho' : LPost (kindOf N l.sender, kindOf N v, false) l.session.remoteIp o := by
          exact ho
        unfold LPost at ho'
        rw [if_pos (show (false = false ∧ deliv (kindOf N l.sender, kindOf N v) = true) from ⟨rfl, hd⟩)] at ho'
        obtain ⟨z, hz, -, hnh⟩ := ho'
        exact ⟨z, hz, hnh⟩
      · intro m hm
        have hm' : LErr (kindOf N l.sender, kindOf N v, false) m := by
          exact hm
        simp [LErr, hd] at hm'
    obtain ⟨ex, hex, z, hz, hznh⟩ := through_of_triple ht'
    have hzn : z.network = rr.network :=
      (Reasoning.importRoute_network hz).1.trans (Reasoning.exportRoute_network hex).1
    obtain ⟨pu, hpu, -⟩ := (checks_parts hc ⟨l.sender, h⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hexm := exports_mem_adv hxs' hpu hlk.2.2.1 hlk.2.2.2.1 hrr hex
    have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
      simp [resolvedIn, hznh, hconn l hl]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs ex hexm z hz hres
    refine ⟨y, hy, ?_⟩
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn, hrn]

end Graph

/-! ## The conclusion -/

variable {N} {k : Fin N.size}

/-- **Every router eventually selects a route for the destination, forever**, from the CB-graph
`graph`, given the checks, the verification conditions of the links, those of `edge0_0`'s
redistribution and the chain certificates. -/
theorem reach_of (hc : Checks N k = true)
    (htab : ∀ l ∈ (linkTable N).links, (linkTable N).Vc l)
    (horig : OrigKeeps N k) (hsome : OrigSome N k) (hch : chainsCheck N k = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) := by
  let G := graph hc htab horig hsome
  refine G.eventuallyStable (X := N.init) (fun v => keepsBlockP_empty)
    ((List.finRange N.size).map fun v => (v, Idx.sel)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    simp only [chainsCheck, List.all_eq_true, List.mem_finRange, forall_const] at hch
    have := connected_of_chainsOk (F := []) (hch v) [] (Nat.le_refl _) (by simp)
    simp only [avoiding_nil] at this
    exact this
  · intro Y _ hQ i
    have := hQ (i, Idx.sel) (by simp)
    obtain ⟨r, hr, hrn, -⟩ := this
    exact ⟨r, hr, hrn⟩

end FatTree.GuardedProof
