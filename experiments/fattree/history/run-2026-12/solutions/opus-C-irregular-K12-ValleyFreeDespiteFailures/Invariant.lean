import experiments.fattree.runs.trial.Links

/-!
# The invariant: every router keeps the destination within its interface

`Inv i x`: router `i` keeps the block of the destination in the interface of its role
(`KeepsBlockP`). Updates keep it (`inv_update`), by `step_blockP`: the structural conditions of
the routers are checked by computation (they mention no route of the destination, only the
configurations), what the links carry by the solver (`table_vc`), and the origination at
`edge0_0` by `route_vc` (`orig_e0`).
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The interface of router `i`. -/
def P (i : Nat) (r : Route) : Prop := Iface (role i) r

/-- Nothing comes from outside the network. -/
def M (_ : Nat) (_ : Ip) (_ : Route) : Prop := False

/-- The invariant of router `i`. -/
def Inv (i : Nat) (x : RouterState) : Prop := KeepsBlockP block (P i) x

/-! ## Structural checks -/

/-- The name of the redistribution policy of every router. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- What is checked of a router by computation: its configuration is the snapshot's, its index
is its position, and its own routes, processes and sessions are as the proof needs. None of it
mentions a route of the destination other than configured base routes. -/
def routerCheck (i : Nat) (r : Router) : Bool := List.and [
  r.index == i,
  decide (i < snapshot.configs.size),
  uniqueHost snapshot snapshot.configs[i]!.hostname,
  r.config.hostname == snapshot.configs[i]!.hostname,
  r.base.all (fun y => !block y.network || (role i == .e0 && y.bgp.isNone && !y.generated)),
  r.conditionalStatics.all (outsideB block ·.network),
  r.vrf.generatedRoutes.all (outsideB block ·.network),
  r.ospfLocal.all (outsideB block ·.network),
  r.isisLocal1.all (outsideB block ·.network),
  r.isisLocal2.all (outsideB block ·.network),
  r.ospf.isNone,
  r.isis.isNone,
  r.announcements.all (outsideB block ·.network),
  r.externalPeers.isEmpty,
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) &&
        p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone
    | none => false),
  r.config.exportBgpFromBgpRib,
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)),
  (role i == .e0) == (i == 108)]


/-- The checks of all routers. -/
def structCheck : Bool :=
  (List.finRange network.size).all fun i => routerCheck i network.routers[i]

theorem structCheck_ok : structCheck = true := by native_decide

theorem routerCheck_of (i : Fin network.size) : routerCheck i network.routers[i] = true := by
  have h := structCheck_ok
  simp only [structCheck, List.all_eq_true] at h
  exact h i (List.mem_finRange i)

/-- What `routerCheck` says, one fact at a time. -/
theorem routerCheck_spec {i : Nat} {r : Router} (h : routerCheck i r = true) :
    r.index = i ∧ i < snapshot.configs.size ∧
    uniqueHost snapshot snapshot.configs[i]!.hostname = true ∧
    r.config.hostname = snapshot.configs[i]!.hostname ∧
    r.base.all (fun y => !block y.network || (role i == .e0 && y.bgp.isNone && !y.generated)) = true ∧
    r.conditionalStatics.all (outsideB block ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    r.ospfLocal.all (outsideB block ·.network) = true ∧
    r.isisLocal1.all (outsideB block ·.network) = true ∧
    r.isisLocal2.all (outsideB block ·.network) = true ∧
    r.ospf = none ∧ r.isis = none ∧
    r.announcements.all (outsideB block ·.network) = true ∧
    r.externalPeers = #[] ∧
    (∃ p, r.bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
        p.redistributionPolicy = some redistName ∧ p.independentNetworkPolicy = none) ∧
    r.config.exportBgpFromBgpRib = true ∧
    (∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true) ∧
    (role i = .e0 ↔ i = 108) := by
  simp only [routerCheck, List.and_cons, List.and_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    split at hb
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hb
      exact ⟨p, hp, hb.1.1, hb.1.2, hb.2⟩
    · cases hb
  · have hl := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
    exact fun l hl' => ⟨(hl l hl').1.1, (hl l hl').1.2, Array.all_eq_true'.mpr (hl l hl').2⟩
  · have hr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    revert hr
    cases role i <;> by_cases hi : i = 108 <;> simp [hi]

theorem index_eq (i : Fin network.size) : network.routers[i].index = i :=
  (routerCheck_spec (routerCheck_of i)).1

theorem config_mem_aux : ∀ N, N = Network.ofSnapshot snapshot → ∀ i : Fin N.size,
    (N.routers[i.val]'i.isLt).config ∈ snapshot.configs := by
  intro N hN i; subst hN; exact config_mem_of_ofSnapshot snapshot i

theorem config_mem (i : Fin network.size) : network.routers[i].config ∈ snapshot.configs :=
  config_mem_aux network (by unfold network; rfl) i

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨_, hlt, hu, hn, _⟩ := routerCheck_spec (routerCheck_of i)
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hn
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  exact config_eq_of_hostname snapshot (config_mem i) hlt hu hn

theorem role_e0 {i : Fin network.size} : role i = .e0 ↔ i.val = 108 :=
  (routerCheck_spec (routerCheck_of i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## The links of the table -/

theorem keep_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := .keep (role l.sender) (role v) } : LinkSpec Label) ∈ table.links := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.getElem_mem_toList _, ?_⟩
  refine List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [index_eq]

theorem main_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (he : role l.sender = .e0) :
    ({ sender := l.sender, receiver := v, session := l.session, main := true,
       label := .main (role l.sender) (role v) } : LinkSpec Label) ∈ table.links := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.getElem_mem_toList _, ?_⟩
  refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, by simp [he]⟩, ?_⟩
  rw [index_eq]

theorem deliver_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hk : deliverKind (role l.sender) (role v) = true) :
    ({ sender := l.sender, receiver := v, session := l.session,
       label := .deliver (role l.sender) (role v) } : LinkSpec Label) ∈ table.links := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.getElem_mem_toList _, ?_⟩
  refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, ?_⟩, ?_⟩
  · rw [index_eq]; exact hk
  · rw [index_eq]

theorem keep_triple {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {x : Route} (hx : BIface (role l.sender) x) (hn : x.network = FatTree.dst) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → BIface (role v) z) (fun _ => True) :=
  table_vc _ (keep_mem hl) x (fun p hp => by cases hp; exact hn) hx

theorem main_triple {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (he : role l.sender = .e0) {x : Route} (hb : x.bgp = none) (hg : x.generated = false)
    (hn : x.network = FatTree.dst) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → BIface (role v) z) (fun _ => True) :=
  table_vc _ (main_mem hl he) x (fun p hp => by cases hp; exact hn) ⟨hb, hg⟩

theorem deliver_triple {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hk : deliverKind (role l.sender) (role v) = true)
    {x : Route} (hx : BIface (role l.sender) x) (hn : x.network = FatTree.dst) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∃ z, o = some z ∧ BIface (role v) z ∧ z.nextHop = .ip l.session.remoteIp)
      (fun _ => False) :=
  table_vc _ (deliver_mem hl hk) x (fun p hp => by cases hp; exact hn) hx

/-! ## Origination at `edge0_0` -/

theorem orig_e0 (p : BgpProcess) (x : Route) (hx : x.bgp = none) (hg : x.generated = false)
    (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 108) p
      (((configAt snapshot 108).routingPolicies.find? redistName).get!) .redistribute x)
      True (fun o => ∀ z, o = some z → BIface .e0 z) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hg hn
  subst hx hg hn
  route_vc [Bgp.redistribute, BIface, AttrOk, down, Bgp.fromMainRib, redistName]

/-! ## The conditions of each router -/

theorem biface_iface {ρ : Role} {r : Route} (h : BIface ρ r) : Iface ρ r := by
  cases ρ <;> first | exact Or.inl h | exact h

theorem iface_cases {ρ : Role} {r : Route} (h : Iface ρ r) :
    BIface ρ r ∨ (ρ = .e0 ∧ r.bgp = none ∧ r.generated = false) := by
  cases ρ
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  all_goals exact Or.inl h

theorem biface_isBgp {ρ : Role} {r : Route} (h : BIface ρ r) : r.isBgpRoute = true :=
  isBgp_of h.1 h.2

theorem inBlock_dst {r : Route} (h : InBlock block r) : r.network = FatTree.dst := by
  simpa [InBlock, block] using h

theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M network.routers[i] := by
  obtain ⟨hidx, _, _, _, hbase, hstat, hgen, hol, hi1, hi2, hospf, hisis, hann, hext,
    ⟨p0, hp0, hagg, hred, hind⟩, hexp, hlinks, hrole⟩ := routerCheck_spec (routerCheck_of i)
  have hcfg := config_eq i
  refine { base := ?_, statics := hstat, generated := hgen, ospfLocal := hol, isisLocal1 := hi1,
           isisLocal2 := hi2, ospfOwn := ?_, isisOwn := ?_, bgp := ?_ }
  · intro y hy hin
    have := Array.all_eq_true'.mp hbase y hy
    simp only [InBlock] at hin
    simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    rw [P, hidx, this.1.1]
    exact Or.inr ⟨this.1.2, this.2⟩
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  refine { announcements := hann, aggregates := ?_, origination := ?_, external := ?_,
           addPaths := ?_, generated := ?_, send := ?_ }
  · intro p hp; rw [hp0] at hp; cases hp; exact hagg
  · intro p hp name mech hm pol hpol x hx hin
    rw [hp0] at hp; cases hp
    rcases iface_cases hx with hx | ⟨he, hxb, hxg⟩
    · rw [redistribute_bgp (biface_isBgp hx)]
      intro y hy; cases hy
    · rw [hidx] at he
      have h108 : i.val = 108 := role_e0.mp he
      simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons, Prod.mk.injEq,
        List.mem_nil_iff, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hpol
        have hpol' : pol = (((configAt snapshot 108).routingPolicies.find? redistName).get!) := by
          rw [← h108, ← hcfg, hpol]; rfl
        rw [hcfg, h108, hpol']
        refine fitsOptP_of_triple (triple_mono (orig_e0 p0 x hxb hxg (inBlock_dst hin)) ?_)
        intro o ho z hz
        rw [P, hidx, he]
        exact biface_iface (ho z hz)
      · simp at hpol
  · intro ip s hs; rw [hext] at hs; simp at hs
  · intro l hl k _; exact (hlinks l hl).2.1
  · intro l hl k _; exact (hlinks l hl).2.2
  · intro l hl k hk x hx hin
    have hlt := (hlinks l hl).1
    have hkk : k = network.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
    subst hkk
    have hcu := config_eq ⟨l.sender, hlt⟩
    rcases iface_cases hx with hx | ⟨he, hxb, hxg⟩
    · refine sendFitsP_of_bgp hcu (biface_isBgp hx) ?_
      rw [hcfg]
      refine triple_mono (keep_triple hl hx (inBlock_dst hin)) ?_
      intro o ho z hz
      rw [P, hidx]
      exact biface_iface (ho z hz)
    · refine sendFitsP_of_main hcu (triple_bgp_none hxb) fun _ => ⟨hxg, ?_⟩
      rw [hcfg]
      refine triple_mono (main_triple hl he hxb hxg (inBlock_dst hin)) ?_
      intro o ho z hz
      rw [P, hidx]
      exact biface_iface (ho z hz)

/-! ## Updates keep the invariant -/

theorem inv_states (Y : Fin network.size → RouterState) (hY : ∀ w : Fin network.size, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w : Fin network.size, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  show KeepsBlockP block (P v) (network.routers[v].update network.routers (network.states Y) x)
  have hidx := index_eq v
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockP hst (blockRouter v) (inv_states Y hY _)
      (by intro a ha; simp [FatTree.Quiet] at hx; subst hx; simp at ha)
      (fun l _ => inv_states Y hY _) (fun l _ => inv_states Y hY _) (fun l _ => inv_states Y hY _)
    rwa [hidx] at this
  · rw [hidx]; exact inv_states Y hY v

end FatTree.Irregular.K12.VF
