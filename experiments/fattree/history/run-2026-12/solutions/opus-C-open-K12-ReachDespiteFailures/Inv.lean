import experiments.fattree.runs.trial.Orig
import experiments.fattree.runs.trial.InvLinks

/-!
# The invariant

Every router keeps the block in its interface (`KeepsBlockP` with `Iface`), its best paths for
the destination are BGP routes of its interface (`BgpIface`), and all its routes are usable for
forwarding. An update keeps it: `step_blockP` and `bgpCandidates_fits`, with the conditions of
the links from the solver (`inv_links`), and `step_fwd`.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Open.K12.network

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Iface (roleAt i)

/-- The BGP routes of the interface of router `i`. -/
def PB (i : Nat) : Route → Prop := BgpIface (roleAt i)

/-- What peers outside the network announce: anything. -/
def M (_ : Nat) (_ : Ip) (_ : Route) : Prop := True

/-- **The invariant** of a router. -/
def Inv (v : Fin n) (x : RouterState) : Prop :=
  KeepsBlockP block (P v) x ∧ Every (FitsP block (PB v)) x.bgpBest ∧ AllFwd x

theorem inv_empty (v : Fin n) : Inv v {} := by
  refine ⟨keepsBlockP_empty, ?_, ?_⟩
  · intro y hy; simp at hy
  · intro y hy; simp [RouterState.routes] at hy

/-! ## The checks, unpacked -/

/-- Router `v`. -/
abbrev rt (v : Fin n) : Router := network.routers[v]

structure Facts (v : Fin n) : Prop where
  index : (rt v).index = v.1
  bgp : (rt v).bgp.isSome = true
  ospf : (rt v).ospf = none
  isis : (rt v).isis = none
  ospfLinks : (rt v).ospfLinks = #[]
  isisLinks : (rt v).isisLinks = #[]
  statics : (rt v).conditionalStatics.all (outsideB block ·.network) = true
  generated : (rt v).vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : (rt v).ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : (rt v).isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : (rt v).isisLocal2.all (outsideB block ·.network) = true
  announcements : (rt v).announcements.all (outsideB block ·.network) = true
  aggregates : (rt v).bgp.all (fun p => p.aggregates.all (outsideB block ·.network)) = true
  links : ∀ l ∈ (rt v).bgpLinks, l.sender < n ∧ l.sender ≠ v.1 ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    ∃ y ∈ (rt v).base, y.nonRouting = false ∧ y.network = Prefix.make l.session.remoteIp y.network.len
  base : ∀ y ∈ (rt v).base, outsideB block y.network = true ∨
    (roleAt v = .e00 ∧ y.bgp = none ∧ y.protocol = .connected ∧ y.generated = false)
  external : ∀ e ∈ (rt v).externalPeers, Staged.rejectsNet dst (rt v).config e.2 = true
  fwd : fwdRouterB (rt v) = true
  role : roleAt v = .e00 → v.1 = 108

theorem facts (v : Fin n) : Facts v := by
  have h := routerOk_of v
  simp only [routerOk, outside, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Array.isEmpty_iff, Array.all_eq_true', Array.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Option.isSome_iff_ne_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, h13, ?_, ?_, ?_, h17, ?_⟩
  · exact Option.isSome_iff_ne_none.mpr h2
  · exact Array.all_eq_true'.mpr h7
  · exact Array.all_eq_true'.mpr h8
  · exact Array.all_eq_true'.mpr h9
  · exact Array.all_eq_true'.mpr h10
  · exact Array.all_eq_true'.mpr h11
  · exact Array.all_eq_true'.mpr h12
  · intro l hl
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, i, hi, f, g⟩ := h14 l hl
    exact ⟨a, b, c, d, Array.all_eq_true'.mpr e, _, Array.getElem_mem hi, f, g⟩
  · intro y hy
    rcases h15 y hy with h | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, c, d⟩
  · intro e he; exact h16 e he
  · intro hr; rcases h18 with h | h
    · exact absurd hr h
    · exact h

/-! ## Interfaces -/

theorem iface_cases {ro : Role} {x : Route} (h : Iface ro x) :
    (ro = .e00 ∧ MainIface x) ∨ BgpIface ro x := by
  cases ro
  · rcases h with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr h
  all_goals exact Or.inr h

theorem iface_of_bgp {ro : Role} {x : Route} (h : BgpIface ro x) : Iface ro x := by
  cases ro
  · exact Or.inr h
  all_goals exact h

theorem bgpIface_isBgp {ro : Role} {x : Route} (h : BgpIface ro x) : x.isBgpRoute = true := by
  cases ro <;> simp only [BgpIface] at h
  · obtain ⟨hg, _, a, ha, _⟩ := h
    exact isBgp_of (Q := fun _ => True) hg ⟨a, ha, trivial⟩
  all_goals
    obtain ⟨hg, a, ha, _⟩ := h
    exact isBgp_of (Q := fun _ => True) hg ⟨a, ha, trivial⟩

theorem fitsOptP_mono {Q Q' : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP block Q e)
    (hQ : ∀ z, Q z → Q' z) : FitsOptP block Q' e :=
  fun y hy hin => hQ y (h y hy hin)

theorem pb_p (i : Nat) (z : Route) (h : PB i z) : P i z := iface_of_bgp h

theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = dst := by
  simpa [InBlock, block] using h

/-! ## The tables -/

theorem cfgAt_eq (u : Fin n) : cfgAt u.1 = (rt u).config := by
  simp only [cfgAt, rt, Fin.getElem_fin]
  rw [getElem!_pos network.routers u.1 u.2]

theorem mem_allLinks (v : Fin n) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    ({ sender := l.sender, receiver := v.1, session := l.session
       label := (roleAt l.sender, roleAt v.1, false) } : Staged.LinkSpec Label) ∈ allLinks := by
  unfold allLinks
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨v.1, v.2, l, ?_, ?_⟩
  · rw [getElem!_pos network.routers v.1 v.2]; exact Array.mem_toList_iff.mpr hl
  · split <;> simp

theorem mem_allLinks_main (v : Fin n) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hr : roleAt l.sender = .e00) :
    ({ sender := l.sender, receiver := v.1, session := l.session, main := true
       label := (roleAt l.sender, roleAt v.1, true) } : Staged.LinkSpec Label) ∈ allLinks := by
  unfold allLinks
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨v.1, v.2, l, ?_, ?_⟩
  · rw [getElem!_pos network.routers v.1 v.2]; exact Array.mem_toList_iff.mpr hl
  · simp [hr]

theorem router_of_some {v : Fin n} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) :
    ∃ h : l.sender < n, k = network.routers[l.sender]'h := by
  have hlt := ((facts v).links l hl).1
  refine ⟨hlt, ?_⟩
  rw [Array.getElem?_eq_getElem hlt] at hk
  exact (Option.some.inj hk).symm

/-- **What a neighbor sends fits**, from the solver's conditions of the links. -/
theorem sendFits (v : Fin n) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (PB v) k l.session.reverse (rt v).config l.session x := by
  obtain ⟨hlt, rfl⟩ := router_of_some hl hk
  have hcu := cfgAt_eq ⟨l.sender, hlt⟩
  have hcv := cfgAt_eq v
  have hnet := net_of_inBlock hin
  rw [← hcv]
  rcases iface_cases hx with ⟨hr, hm⟩ | hb
  · have hvc := inv_links _ (mem_allLinks_main v hl hr) x (fun p hp => by cases hp; exact hnet) hm
    exact sendFitsP_of_main hcu.symm (triple_bgp_none hm.1) (fun _ => ⟨hm.2.2, hvc⟩)
  · have hvc := inv_links _ (mem_allLinks v hl) x (fun p hp => by cases hp; exact hnet) hb
    exact sendFitsP_of_bgp hcu.symm (bgpIface_isBgp hb) hvc

/-! ## Origination -/

theorem e00_eq {v : Fin n} (h : roleAt v = .e00) : v = e00 := Fin.ext ((facts v).role h)

theorem rt_e00_config : (rt e00).config = snapshot.configs[108]! := by
  rw [← e00_config]; simp only [rt, e00, Fin.getElem_fin]; rw [getElem!_pos network.routers 108 size_gt]

theorem e00_bgp {p : BgpProcess} (hp : (rt e00).bgp = some p) :
    p.routerId = ⟨2886729770⟩ ∧ p.ebgpAdminCost = 20 ∧
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none ∧ (rt e00).config.exportBgpFromBgpRib = true := by
  have hok := e00Ok_eq
  simp only [e00Ok, Bool.and_eq_true, beq_iff_eq] at hok
  have hp' : (network.routers[108]!).bgp = some p := by
    rw [getElem!_pos network.routers 108 size_gt]; exact hp
  rw [hp'] at hok
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨⟨_, hexp⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩, _⟩, _⟩, _⟩ := hok
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [getElem!_pos network.routers 108 size_gt] at hexp
  exact hexp

/-- **Redistribution fits**: only `edge0_0` originates the destination, by the solver's
condition on its redistribution policy. -/
theorem origination (v : Fin n) (p : BgpProcess) (hp : (rt v).bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hm : (name, mech) ∈ bgpOrigination (rt v).config p) (pol : RoutingPolicy)
    (hpol : name.bind (rt v).config.routingPolicies.find? = some pol) (x : Route) (hx : P v x)
    (hin : InBlock block x) :
    FitsOptP block (PB v) (Bgp.redistribute (rt v).config p pol mech x) := by
  rcases iface_cases hx with ⟨hr, hmain⟩ | hb
  · obtain rfl := e00_eq hr
    obtain ⟨hrid, hadm, hred, hind, hexp⟩ := e00_bgp hp
    simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons, Prod.mk.injEq,
      List.mem_nil_iff, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [rt_e00_config] at hpol ⊢
      have ht := redist_e00 p hrid hadm pol (by simpa using hpol) x hmain (net_of_inBlock hin)
      intro y hy _
      obtain ⟨o, ho, z, hz, _, hz2⟩ := of_triple_ok ht
      rw [ho] at hy; cases hy; cases hz
      show BgpIface (roleAt 108) y
      rw [show roleAt 108 = .e00 from hr]
      exact hz2
    · simp at hpol
  · rw [redistribute_bgp (bgpIface_isBgp hb)]
    intro y hy; cases hy

/-! ## An update keeps the invariant -/

theorem states_eq (Y : Fin n → RouterState) {k : Nat} (h : k < n) :
    network.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem open_fwd {v : Fin n} {x : Input} (hx : FatTree.Open network v x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_nh {v : Fin n} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem blockRouter (v : Fin n) : BlockRouterP network block P M (rt v) := by
  have F := facts v
  have hidx := F.index
  refine ⟨?_, F.statics, F.generated, F.ospfLocal, F.isisLocal1, F.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy
    rcases F.base y hy with h | ⟨hr, hb, hp, hg⟩
    · exact fitsP_of_outside (outside_of_outsideB h)
    · intro _
      rw [hidx]
      show Iface (roleAt v) y
      rw [hr]
      exact Or.inl ⟨hb, hp, hg⟩
  · unfold OspfOwnP; rw [F.ospf]; trivial
  · unfold IsisOwnP; rw [F.isis]; trivial
  · refine ⟨F.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have := F.aggregates
      rw [hp] at this
      simpa using this
    · intro p hp name mech hm pol hpol x hx hin
      rw [hidx] at hx ⊢
      exact fitsOptP_mono (origination v p hp name mech hm pol hpol x hx hin) (pb_p v)
    · intro ip s hs x _ hin y hy
      exact absurd hy (Staged.import_none_of_rejects (F.external _ hs) (net_of_inBlock hin))
    · intro l hl _ _
      exact (F.links l hl).2.2.1
    · intro l hl _ _
      exact (F.links l hl).2.2.2.2.1
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (sendFits v hl hk hx hin).mono (pb_p v)

theorem step_inv (v : Fin n) (Y : Fin n → RouterState) (hY : ∀ w, Inv w (Y w)) (x : Input)
    (hx : FatTree.Open network v x) {st : RouterState}
    (h : (rt v).step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have F := facts v
  have hidx := F.index
  have hold : network.states Y (rt v).index = Y v := by rw [hidx, states_eq Y v.2]
  have hlinks : ∀ l ∈ (rt v).bgpLinks, KeepsBlockP block (P l.sender) (network.states Y l.sender) := by
    intro l hl
    have hlt := (F.links l hl).1
    rw [states_eq Y hlt]
    exact (hY _).1
  have hkeep := step_blockP (M := M) h (blockRouter v) (by rw [hold, hidx]; exact (hY v).1)
    (fun _ _ _ => trivial) (by intro l hl; rw [F.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [F.isisLinks] at hl; simp at hl) hlinks
  rw [hidx] at hkeep
  refine ⟨hkeep, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp F.bgp
    obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgpStep
    have hcands := bgpCandidates_fits (Q := PB v) (Pold := P v) (Pk := P) (M := M v) hc
      F.announcements (by have := F.aggregates; rw [hp] at this; simpa using this)
      (origination v p hp) (fun ip s hs y _ hin z hz =>
        absurd hz (Staged.import_none_of_rejects (F.external _ hs) (net_of_inBlock hin)))
      (fun l hl _ _ => (F.links l hl).2.2.1) (fun l hl _ _ => (F.links l hl).2.2.2.2.1)
      (fun l hl k hk y hy hin => sendFits v hl hk hy hin)
      (by rw [hold]; exact (Every.ofKeepsP (hY v).1).1) (fun _ _ _ => trivial)
      (fun l hl => (Every.ofKeepsP (hlinks l hl)).1)
      (fun l hl => (Every.ofKeepsP (hlinks l hl)).2.2.1)
    intro y hy
    have : y ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y (rt v).index).main)
        (network.states Y (rt v).index).bgp cands).2 := by
      rw [← heq]; exact hy
    exact hcands y (mem_selectBgp (Or.inr this))
  · refine step_fwd h F.fwd (fun k => ?_) (open_fwd hx)
    by_cases hk : k < n
    · rw [states_eq Y hk]; exact (hY _).2.2
    · simp only [Network.states, hk, ↓reduceDIte]
      intro y hy; simp [RouterState.routes] at hy

end FatTree.Open.K12.Trial
