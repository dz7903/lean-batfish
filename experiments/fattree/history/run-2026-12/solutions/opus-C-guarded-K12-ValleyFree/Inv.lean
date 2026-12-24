import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.PathsSpec
import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant: every router keeps the destination's block within its interface

`KeepsBlockP block (P v)`, kept by every update (`step_blockP`) from the conditions on each
router (`BlockRouterP`): structural ones from `checks_ok`, the links' from the solver
(`links_vc`, a hypothesis here), and `edge0_0`'s redistribution from the solver (`e00_orig`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network roleOf parentOf snapshot Network.ofSnapshot Network.build

/-- The interface of router `v`. -/
def P (v : Nat) : Route → Prop := Iface (roleOf v)

/-- Peers outside the network announce nothing. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem rc {v : Nat} (hv : v < network.size) : routerCheck v = true := by
  have h := checks_ok
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.2 v (by rw [← h.1.1.1.1]; exact hv)

theorem e00c : e00Check = true := by
  have h := checks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  exact h.2

theorem size_eq : network.size = 180 := by
  have h := checks_ok
  simp only [allChecks, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem iface_paths {ρ : Role} {x : Route} (h : Iface ρ x) : Paths ρ x := by
  cases ρ <;> simp only [Iface] at h <;> first | exact h.1 | exact h.elim

theorem iface_gen {ρ : Role} {x : Route} (h : Iface ρ x) : x.generated = false := by
  cases ρ <;> simp only [Iface] at h <;> first | exact h.2.1 | exact h.elim

theorem bgp_isSome_of {ρ : Role} {x : Route} (h : Iface ρ x) (hne : ∀ l ∈ listsOf ρ, l ≠ []) :
    x.bgp.isSome = true := by
  obtain ⟨l, hl, hp⟩ := paths_spec (iface_paths h)
  cases hb : x.bgp with
  | some _ => rfl
  | none =>
    exfalso
    have : x.asPath = #[] := by simp [Route.asPath, hb]
    rw [this] at hp
    have hl0 : l = [] := by
      have := congrArg Array.size hp
      simpa using this.symm
    exact hne l hl hl0


set_option hygiene false in
/-- The checks on router `v`, one hypothesis each (`h1` ... `h18`). -/
macro "rc_facts " hv:term : tactic => `(tactic| (
  have h := rc $hv
  simp only [routerCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h))

theorem getElem!_eq {v : Nat} (hv : v < network.size) :
    network.routers[v]! = network.routers[v] := by simp [hv]

theorem index_eq {v : Nat} (hv : v < network.size) : network.routers[v].index = v := by
  rc_facts hv
  rw [getElem!_eq hv] at h1
  simpa using h1

theorem role_e00 {v : Nat} (hv : v < network.size) : roleOf v = .e00 ↔ v = 108 := by
  rc_facts hv
  revert h15
  cases roleOf v <;> by_cases h : v = 108 <;> simp [h]

/-- A route of an interface other than `edge0_0`'s has BGP attributes. -/
theorem bgp_isSome {v : Nat} (hv : v < network.size) (h108 : v ≠ 108) {x : Route}
    (hx : P v x) : x.bgp.isSome = true := by
  rc_facts hv
  have hne : roleOf v ≠ .e00 := fun h => h108 ((role_e00 hv).mp h)
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.all_eq_true, bne_iff_ne] at h17
  exact bgp_isSome_of hx h17

theorem states_inv {Y : Fin network.size → RouterState}
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, _⟩
  · exact keepsBlockP_empty

theorem e00_parts : (match network.routers[108]!.bgp with
    | some p => p.routerId == ⟨2886729770⟩ && p.ebgpAdminCost == 20 &&
        p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy == none && p.aggregates.isEmpty
    | none => false) = true ∧
    network.routers[108]!.config.exportBgpFromBgpRib = true ∧
    network.routers[108]!.announcements.isEmpty = true ∧
    (snapshot.configs[108]!.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true ∧
    network.routers[108]!.config.hostname = "edge0_0" ∧
    snapshot.configs[108]!.hostname = "edge0_0" ∧
    uniqueHost snapshot "edge0_0" = true ∧
    (network.routers[108]!.base.any (fun y => y.network == FatTree.dst && y.bgp.isNone &&
      !y.generated && y.admin == 0 && y.metric == 0 && !y.nonRouting &&
      y.protocol == .connected)) = true := by
  have h := e00c
  simp only [e00Check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem cfg_e00 : network.routers[108]!.config = snapshot.configs[108]! := by
  obtain ⟨_, _, _, _, h5, h6, h7, _⟩ := e00_parts
  have hs := size_eq
  have hsz : snapshot.configs.size = 180 := by
    have h' := checks_ok
    simp only [allChecks, Bool.and_eq_true, beq_iff_eq] at h'
    exact h'.1.1.1.2
  have hmem : network.routers[108]!.config ∈ snapshot.configs := by
    have hnet : network = Network.ofSnapshot snapshot := by unfold network; rfl
    have gen : ∀ N : Network, N = Network.ofSnapshot snapshot →
        ∀ (i : Nat) (h : i < N.size), N.routers[i].config ∈ snapshot.configs := by
      intro N hN i h; subst hN; exact config_mem_of_ofSnapshot snapshot ⟨i, h⟩
    rw [getElem!_eq (by omega)]
    exact gen network hnet 108 (by omega)
  have := config_eq_of_hostname snapshot hmem (j := 108) (by omega)
    (by rw [← getElem!_pos snapshot.configs 108 (by omega), h6]; exact h7)
    (by rw [← getElem!_pos snapshot.configs 108 (by omega), h6, h5])
  rw [this, getElem!_pos]

/-! ## `edge0_0`'s redistribution, by the solver -/

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
theorem e00_redist (pol : RoutingPolicy) (p : BgpProcess) (hp1 : p.routerId = ⟨2886729770⟩)
    (hp2 : p.ebgpAdminCost = 20)
    (hpol : snapshot.configs[108]!.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol)
    (x : Route) (hx : Iface .e00 x) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute snapshot.configs[108]! p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e00 z) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Paths, Clean, down, Route.asPath, Route.communities,
    Option.map_some, Option.getD_some, Option.map_none, Option.getD_none] at hx hn ⊢
  all_goals subst hn
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, hp1, hp2, Iface, Paths, Clean,
    down, Route.asPath, Route.communities, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, Option.isSome_some, Option.isSome_none]
  all_goals first
    | (simp_all; done)
    | (add_path_facts; path_lengths; crush)

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
theorem e00_redist_some (pol : RoutingPolicy) (p : BgpProcess) (hp1 : p.routerId = ⟨2886729770⟩)
    (hp2 : p.ebgpAdminCost = 20)
    (hpol : snapshot.configs[108]!.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hpr : x.protocol = .connected) :
    Triple (Bgp.redistribute snapshot.configs[108]! p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hn hb hg hpr
  subst hn hb hg hpr
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, hp1, hp2]
  all_goals first
    | (simp_all; done)
    | (add_path_facts; path_lengths; crush)


theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = FatTree.dst := by
  simpa [InBlock, block] using h

theorem spec_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {s : LinkSpec Lbl} (hs : s ∈ specsOf network.routers[v]) : s ∈ table.links := by
  simp only [table]
  exact List.mem_flatMap.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem _), hs⟩

/-- The specifications of a link: what it keeps, what it keeps of main-RIB routes, what it
delivers. -/
def keepSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session,
    label := { src := roleOf l.sender, dst := roleOf r.index, deliver := false } }

def mainSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session, main := true,
    label := { src := roleOf l.sender, dst := roleOf r.index, deliver := false, main := true } }

def delSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session,
    label := { src := roleOf l.sender, dst := roleOf r.index, deliver := true } }

theorem sendFits (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) (hlt : l.sender < network.size)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (P network.routers[v].index) k l.session.reverse network.routers[v].config
      l.session x := by
  have hv := v.isLt
  have hidx : network.routers[v].index = v.val := index_eq hv
  have hnet := net_of_inBlock hin
  have hkk : network.routers[l.sender] = k := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  have hcu : k.config = table.cfg l.sender := by
    simp only [table]; rw [getElem!_eq hlt, hkk]
  have hcv : table.cfg network.routers[v].index = network.routers[v].config := by
    simp only [table]; rw [hidx, getElem!_eq hv]; rfl
  have hmem := spec_mem hl (s := keepSpec network.routers[v] l) (by
    unfold specsOf keepSpec
    exact List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, by simp⟩)
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hb : x.bgp.isSome with
    | false =>
      exact triple_bgp_none (by simpa using hb)
    | true =>
      have := hvc _ hmem x (fun p hp => by cases hp; exact hnet) ⟨hx, by simpa [keepSpec] using hb⟩
      simp only [keepSpec] at this
      rw [hcv] at this
      exact triple_err_true this
  · intro hbr
    have hg := iface_gen hx
    have hb : x.bgp = none := by
      simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hbr
      simpa using hbr
    refine ⟨hg, ?_⟩
    have h108 : l.sender = 108 := by
      refine Classical.byContradiction fun hne => ?_
      have := bgp_isSome hlt hne hx
      rw [hb] at this; cases this
    have hrole : roleOf l.sender = .e00 := (role_e00 hlt).mpr h108
    have hmem' := spec_mem hl (s := mainSpec network.routers[v] l) (by
      unfold specsOf mainSpec
      exact List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, by simp [hrole]⟩)
    have := hvc _ hmem' x (fun p hp => by cases hp; exact hnet) ⟨hx, by simpa [mainSpec] using hb⟩
    simp only [mainSpec] at this
    rw [hcv] at this
    exact triple_err_true this


theorem e00_facts : ∃ p, network.routers[108]!.bgp = some p ∧ p.routerId = ⟨2886729770⟩ ∧
    p.ebgpAdminCost = 20 ∧ p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none ∧
    network.routers[108]!.config.exportBgpFromBgpRib = true := by
  obtain ⟨h1, h2, _⟩ := e00_parts
  revert h1
  cases hb : network.routers[108]!.bgp with
  | none => simp
  | some p =>
    intro h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨p, rfl, h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h2⟩

theorem origination (v : Fin network.size) (p : BgpProcess)
    (hp : network.routers[v].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hmem : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hx : P network.routers[v].index x) (hin : InBlock block x) :
    FitsOptP block (P network.routers[v].index)
      (Bgp.redistribute network.routers[v].config p pol mech x) := by
  have hv := v.isLt
  have hidx : network.routers[v].index = v.val := index_eq hv
  rw [hidx] at hx ⊢
  cases hbr : x.isBgpRoute with
  | true =>
    rw [redistribute_bgpRoute hbr]
    intro y hy; cases hy
  | false =>
    have hg := iface_gen hx
    have hb : x.bgp = none := by
      simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hbr
      simpa using hbr
    have h108 : v.val = 108 := by
      refine Classical.byContradiction fun hne => ?_
      have := bgp_isSome hv hne hx
      rw [hb] at this; cases this
    have hrole : roleOf v = .e00 := (role_e00 hv).mpr h108
    obtain ⟨p', hp', hp1, hp2, hp3, hp4, hp5⟩ := e00_facts
    have hr : network.routers[v] = network.routers[108]! := by
      rw [getElem!_eq (by omega)]; simp [h108]
    rw [hr] at hp hmem hpol ⊢
    rw [hp] at hp'
    cases hp'
    simp only [bgpOrigination, hp5, ↓reduceIte, hp3, hp4, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      rw [cfg_e00] at hpol ⊢
      have hx' : Iface .e00 x := by simpa only [P, hrole] using hx
      have := e00_redist pol p hp1 hp2 hpol x hx' (net_of_inBlock hin)
      refine fitsOptP_of_triple ?_
      simp only [P, hrole]
      exact this
    · simp at hpol

theorem blockRouter (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) :
    BlockRouterP network block P M network.routers[v] := by
  have hv := v.isLt
  show BlockRouterP network block P M network.routers[v.val]
  have hidx : network.routers[v.val].index = v.val := index_eq hv
  rc_facts hv
  rw [getElem!_eq hv] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  simp only [Array.all_eq_true'] at h12 h13
  refine { base := ?_, statics := h2, generated := h3, ospfLocal := h4, isisLocal1 := h5,
             isisLocal2 := h6, ospfOwn := ?_, isisOwn := ?_, bgp := ?_ }
  · intro y hy
    have := h13 y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this with ho | ⟨⟨hb, hg⟩, h108⟩
    · exact fitsP_of_outside (outside_of_outsideB ho)
    · intro _
      rw [hidx]
      show Iface (roleOf v) y
      rw [(role_e00 hv).mpr h108]
      simp [Iface, Paths, Clean, down, Route.asPath, Route.communities, hb, hg,
        CommunitySet.contains_empty, AsPath.render]
  · unfold OspfOwnP
    rw [Option.isNone_iff_eq_none.mp h7]
    trivial
  · unfold IsisOwnP
    rw [Option.isNone_iff_eq_none.mp h8]
    trivial
  · refine { announcements := h9, aggregates := ?_, origination := ?_, external := ?_,
               addPaths := ?_, generated := ?_, send := ?_ }
    · intro p hp
      rw [hp] at h10
      simp only [Bool.and_eq_true] at h10
      exact h10.1
    · exact origination v
    · intro ip s hmem
      simp only [Array.isEmpty_iff] at h11
      rw [h11] at hmem
      simp at hmem
    · intro l hl k _
      have := h12 l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
    · intro l hl k _
      have := h12 l hl
      simp only [Bool.and_eq_true] at this
      exact this.1.2
    · intro l hl k hk x hx hin
      have := h12 l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact sendFits hvc v hl this.1.1.1 hk hx hin

/-- **Updates keep the invariant.** -/
theorem inv_update (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) :
    KeepsBlockP block (P v) (network.system.update v Y x) := by
  have hstep : network.stepCheck = true := by
    have h' := checks_ok
    simp only [allChecks, Bool.and_eq_true] at h'
    exact h'.1.1.2
  obtain ⟨st, hst, heq⟩ := update_ok network hstep v Y x (by rw [hx]; simp)
  rw [heq]
  have := step_blockP (M := M) hst (blockRouter hvc v) (states_inv hY _)
    (by rw [hx]; simp) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
    (fun l _ => states_inv hY _)
  have hidx : network.routers[v].index = v.val := index_eq v.isLt
  rwa [hidx] at this

end FatTree.Guarded.K12.Trial
