import experiments.fattree.runs.trial.InvLinks
import experiments.fattree.runs.trial.Config

/-!
# The invariant: every router keeps the destination in its interface

`Inv v x`: router `v` in state `x` keeps the block (the destination) in its interface
(`KeepsBlockP block (Iface (kindOf v)) x`). Updates keep it (`inv_update`), by `step_blockP`:
the conditions on each router (`BlockRouterP`) come from

* checks on the configurations that mention no route (`routersOk`, by `native_decide`);
* the solver's verification conditions of every BGP link (`inv_links`, by `link_classes`);
* the solver's verification condition of the redistribution at `edge0_0` (`orig_vc`);
* for the peers outside the network, the import policies, which reject the destination whatever
  its attributes (`Staged.rejectsNet`, a check on the configuration).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option crush.timeout 120

/-- The interface of router `u`. -/
def P (u : Nat) : Route → Prop := Iface (kindOf u)

/-- What peers outside the network announce: anything. -/
def M (_ : Nat) (_ : Ip) (_ : Route) : Prop := True

/-- The invariant of router `v`. -/
def Inv (v : Nat) (x : RouterState) : Prop := KeepsBlockP block (P v) x

/-! ## Checks on the configurations -/

/-- The conditions on router `r`, at index `i`, that mention no route. -/
def routerOk (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.all (outsideB block ·.network) &&
  (r.bgp.all fun p => p.aggregates.all (outsideB block ·.network) &&
    p.independentNetworkPolicy.isNone &&
    (kindOf i != 0 || p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~")) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)) &&
  r.externalPeers.all (fun e => rejectsNet dst r.config e.2) &&
  r.base.all (fun y => outsideB block y.network || (kindOf i == 0 && y.bgp.isNone && !y.generated))

def routersOk (N : Network) : Bool :=
  (List.finRange N.size).all fun i => routerOk N i N.routers[i]

theorem routers_check : routersOk network = true := by native_decide

/-- Only `edge0_0`, router 300, is of kind 0; no router is of kind 6. -/
theorem kinds_ok : (List.range 500).all (fun i => (kindOf i != 0 || i == 300) && kindOf i != 6) = true := by
  native_decide

theorem kind0 {i : Nat} (hi : i < 500) (h : kindOf i = 0) : i = 300 := by
  have := List.all_eq_true.mp kinds_ok i (List.mem_range.mpr hi)
  simp only [h, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  simpa using this.1

theorem kind_ne6 {i : Nat} (hi : i < 500) : kindOf i ≠ 6 := by
  have := List.all_eq_true.mp kinds_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact this.2

theorem size_eq : network.size = 500 := by native_decide

/-! ## Interfaces -/

theorem iface_bgp {k : Nat} (hk : k ≠ 0) {r : Route} (h : Iface k r) : IsBgp r := by
  match k, hk, h with
  | 1, _, h => exact h.1
  | 2, _, h => exact h.1
  | 3, _, h => exact h.1
  | 4, _, h => exact h.1
  | 5, _, h => exact h.1
  | 7, _, h => exact h.1
  | 8, _, h => exact h.1
  | k + 9, _, h => exact h.1
  | 6, _, h => exact h.1

theorem isBgpRoute_of {r : Route} (h : IsBgp r) : r.isBgpRoute = true := by
  simp [Route.isBgpRoute, h.1, h.2.1]

theorem preOf_of {k : Nat} (hk : k ≠ 6) {r : Route} (h : Iface k r) (hb : r.bgp.isSome = true) :
    PreOf k r := by
  unfold PreOf
  split
  · exact absurd rfl hk
  · exact ⟨h, hb⟩

theorem recv_of {lab : Nat × Nat} {z : Route} (h : Recv lab z) : Iface lab.2 z := by
  unfold Recv at h
  split at h
  · exact h.elim
  · exact h

theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = dst := by
  simpa [InBlock, block] using h

/-! ## The redistribution at `edge0_0` -/

/-- The redistribution policy of `edge0_0`, written out. -/
def polO : RoutingPolicy :=
  { name := "~BGP_REDISTRIBUTION_POLICY:default~",
    statements :=
      #[.setWeight 32768,
        .ifThen (.conjunction #[.matchPrefixSet (.explicit #[{ «prefix» := { addr := { bits := 2886729838 }, len := 32 }, lengthRange := { lo := 32, hi := 32 } }]),
              (BooleanExpr.matchProtocol #[.aggregate, .bgp, .ibgp]).not])
          #[.setOrigin .igp, .static .exitAccept] #[],
        .ifThen (.conjunction #[.matchPrefixSet (.explicit #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 }, lengthRange := { lo := 24, hi := 24 } }]),
              (BooleanExpr.matchProtocol #[.aggregate, .bgp, .ibgp]).not])
          #[.setOrigin .igp, .static .exitAccept] #[],
        .static .exitReject] }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polO_eq :
    (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some polO := by
  rfl

theorem orig_vc (p : BgpProcess) (x : Route) (hx : x.network = dst) (h0 : Iface 0 x) :
    Triple (Bgp.redistribute (configAt snapshot 300) p polO .redistribute x) True
      (fun o => ∀ z, o = some z → Iface 0 z) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Route.asPath, Route.communities, Option.map_some, Option.getD_some,
    Option.map_none, Option.getD_none] at h0 hx ⊢
  all_goals subst hx
  all_goals route_vc [Bgp.redistribute, polO, Bgp.fromMainRib, Route.asPath, Route.communities,
    Option.map_some, Option.getD_some]

/-! ## The conditions on each router -/

theorem mem_linksOf {N : Network} {r : Router} (hr : r ∈ N.routers.toList) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) :
    ({ sender := l.sender, receiver := r.index, session := l.session,
       label := (kindOf l.sender, kindOf r.index) } : LinkSpec (Nat × Nat)) ∈ linksOf N ∧
    (kindOf l.sender = 0 →
      ({ sender := l.sender, receiver := r.index, session := l.session, main := true,
         label := (6, kindOf r.index) } : LinkSpec (Nat × Nat)) ∈ linksOf N) := by
  have hl' : l ∈ r.bgpLinks.toList := Array.mem_toList_iff.mpr hl
  constructor
  · unfold linksOf
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    dsimp only
    split <;> simp
  · intro h0
    unfold linksOf
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    dsimp only
    rw [if_pos h0]
    simp

theorem invTable_links : invTable.links = linksOf network := by simp only [invTable, links]

theorem inv_links_net : ∀ l ∈ linksOf network, invTable.Vc l := by
  rw [← invTable_links]; exact inv_links

theorem inv_links' {N : Network} (hN : N = network) : ∀ l ∈ linksOf N, invTable.Vc l := by
  rw [hN]; exact inv_links_net

theorem routerOk_of {N : Network} (hN : N = network) (v : Fin N.size) :
    routerOk N v N.routers[v] = true :=
  List.all_eq_true.mp (hN ▸ routers_check : routersOk N = true) v (List.mem_finRange v)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- What a neighbor of router `v` sends of its interface, imported by `v`, satisfies `Q`, when
what the links of `v` carry does. -/
theorem send_fits {N : Network} (hN : N = network) (v : Fin N.size) {Q : Route → Prop}
    (hQ : ∀ l ∈ N.routers[v].bgpLinks, ∀ z, Recv (kindOf l.sender, kindOf v.val) z → Q z)
    (hQ6 : ∀ l ∈ N.routers[v].bgpLinks, kindOf l.sender = 0 → ∀ z, Recv (6, kindOf v.val) z → Q z) :
    ∀ l ∈ N.routers[v].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
      SendFitsP block Q k l.session.reverse N.routers[v].config l.session x := by
  have hsz : N.size = 500 := hN ▸ size_eq
  have hc := routerOk_of hN v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlinks⟩, _⟩, _⟩ := hc
  have hcfg := config_eq hN v
  intro l hl k hk x hx hin
  have hlt : l.sender < N.size := by
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hkk : N.routers[l.sender] = k := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  have hkcfg : k.config = configAt snapshot l.sender := by
    rw [← hkk]; exact config_eq hN ⟨l.sender, hlt⟩
  obtain ⟨hmem, hmain⟩ := mem_linksOf (Array.getElem_mem_toList (i := v.val) (h := v.isLt)) hl
  have hvc := inv_links' hN _ hmem
  have hvc6 := fun h => inv_links' hN _ (hmain h)
  have hidx' : N.routers[v.val].index = v.val := hidx
  simp only [LinkTable.Vc, invTable, xfer, hidx'] at hvc hvc6
  have hne6 : kindOf l.sender ≠ 6 := kind_ne6 (hsz ▸ hlt)
  rw [hcfg]
  refine sendFitsP_of_main hkcfg ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have := hvc x (fun p hp => by cases hp; exact net_of_inBlock hin)
        (preOf_of hne6 hx (by simp [hb]))
      exact triple_mono this fun o h z hz => hQ l hl z (h z hz)
  · intro hnb
    by_cases hk0 : kindOf l.sender = 0
    · have hx0 : Iface 0 x := by unfold P at hx; rwa [hk0] at hx
      have hg : x.generated = false := hx0.1
      have hb : x.bgp = none := by
        simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hnb
        exact hnb
      refine ⟨hg, ?_⟩
      have := hvc6 hk0 x (fun p hp => by cases hp; exact net_of_inBlock hin) ⟨hx0, hb⟩
      exact triple_mono this fun o h z hz => hQ6 l hl hk0 z (h z hz)
    · have := isBgpRoute_of (iface_bgp hk0 hx)
      rw [this] at hnb; cases hnb

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem blockRouter {N : Network} (hN : N = network) (v : Fin N.size) :
    BlockRouterP N block P M N.routers[v] := by
  have hsz : N.size = 500 := hN ▸ size_eq
  have hc := List.all_eq_true.mp (hN ▸ routers_check : routersOk N = true) v (List.mem_finRange v)
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hstat⟩, hgen⟩, hol⟩, hil1⟩, hil2⟩, hospf⟩, hisis⟩, _⟩, _⟩, hann⟩,
    hbgp⟩, hlinks⟩, hext⟩, hbase⟩ := hc
  have hcfg := config_eq hN v
  refine ⟨?_, hstat, hgen, hol, hil1, hil2, ?_, ?_, ?_⟩
  · -- base routes
    intro y hy hin
    have := (Array.all_eq_true'.mp hbase) y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at this
    rcases this with hout | ⟨⟨hk, hb⟩, hg⟩
    · exact absurd hin (outside_of_outsideB hout)
    · show Iface (kindOf N.routers[v].index) y
      rw [hidx, hk]
      refine ⟨hg, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | rfl | simp [Route.asPath, Route.communities, hb, CommunitySet.contains, AsPath.length_nil, AsPath.render]
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hp] at hbgp
    simp only [Option.all_some, Bool.and_eq_true] at hbgp
    exact hbgp.1.1
  · -- origination
    intro p hp name mech hnm pol hpol x hx hin y hy
    by_cases hk : kindOf N.routers[v].index = 0
    · have h300 : v.val = 300 := kind0 (hsz ▸ v.isLt) (hidx ▸ hk)
      rw [hp] at hbgp
      simp only [Option.all_some, Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq,
        beq_iff_eq] at hbgp
      obtain ⟨⟨_, hind⟩, hred⟩ := hbgp
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hred
      have hred := hred.resolve_left (by rw [← hidx]; simpa using hk)
      rw [hcfg, h300] at hnm hpol hy
      unfold bgpOrigination at hnm
      have hexp : (configAt snapshot 300).exportBgpFromBgpRib = true := by native_decide
      rw [if_pos hexp] at hnm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hred] at hpol
        simp only [Option.bind_some] at hpol
        rw [polO_eq] at hpol
        cases hpol
        have hx0 : Iface 0 x := by
          have : P N.routers[v].index x := hx
          unfold P at this; rwa [hk] at this
        have hz : Iface 0 y := of_triple (orig_vc p x (net_of_inBlock hin) hx0) hy y rfl
        intro _
        show Iface (kindOf N.routers[v].index) y
        rw [hk]; exact hz
      · rw [hind] at hpol; cases hpol
    · have hb : x.isBgpRoute = true := isBgpRoute_of (iface_bgp hk hx)
      rw [redistribute_bgpRoute hb] at hy
      cases hy
  · -- peers outside the network
    intro ip s hmem x _ hin y hy
    have := (Array.all_eq_true'.mp hext) (ip, s) hmem
    exact (import_none_of_rejects this (net_of_inBlock hin) hy).elim
  · intro l hl k _
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  · intro l hl k _
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true] at this
    exact this.2
  · -- what neighbors send
    rw [hidx]
    exact send_fits hN v (fun _ _ z h => recv_of h) (fun _ _ _ z h => recv_of h)

/-! ## Updates keep the invariant -/

theorem states_keeps {N : Network} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, Inv w.val (Y w)) (k : Nat) : KeepsBlockP block (P k) (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact keepsBlockP_empty

theorem states_self {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  unfold Network.states
  rw [dif_pos v.isLt]

set_option maxRecDepth 100000 in
/-- **Updates keep the invariant.** -/
theorem inv_update {N : Network} (hN : N = network) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hY : ∀ w : Fin N.size, Inv w.val (Y w)) : Inv v.val (N.system.update v Y x) := by
  have hc := routerOk_of hN v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hol⟩, hil⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  show KeepsBlockP block (P v.val) (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockP hst (blockRouter hN v) (states_keeps hY _) (fun _ _ _ => trivial)
      (fun l hl => by rw [hol] at hl; simp at hl) (fun l hl => by rw [hil] at hl; simp at hl)
      (fun l _ => states_keeps hY _)
    rwa [hidx] at this
  · rw [hidx, states_self]
    exact hY v

end FatTree.Open.K20.Sol
