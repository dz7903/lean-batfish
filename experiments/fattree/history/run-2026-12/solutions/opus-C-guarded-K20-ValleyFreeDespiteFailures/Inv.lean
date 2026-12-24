import experiments.fattree.runs.trial.Checks

/-!
# The invariant: every update keeps the block within the interfaces (`step_blockP`)

Stated for any network `N` that passes the checks, with the verification conditions of its
links as hypotheses; `Solution.lean` instantiates it with the fat tree.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The interface of router `k` of `N`. -/
def PnOf (N : Network) (k : Nat) : Route → Prop := P (roleIn N k)

/-- The invariant of router `v`. -/
def Inv (N : Network) (v : Fin N.size) (x : RouterState) : Prop := KeepsBlockP block (PnOf N v.val) x

/-- The verification conditions of the links that keep the interfaces (`fitsTable`), for a
network `N`. -/
def FitsVcs (N : Network) : Prop :=
  ∀ (v : Fin N.size), ∀ l ∈ N.routers[v].bgpLinks, ∀ x : Route, x.network = FatTree.dst →
    (roleIn N l.sender ≠ .e00 → P (roleIn N l.sender) x →
      Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
        (fun o => ∀ z, o = some z → P (roleIn N v) z) (fun _ => True)) ∧
    (roleIn N l.sender = .e00 → Originated x →
      Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
        (fun o => ∀ z, o = some z → P (roleIn N v) z) (fun _ => True)) ∧
    (roleIn N l.sender = .e00 → Connected x →
      Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
        (fun o => ∀ z, o = some z → P (roleIn N v) z) (fun _ => True))

/-- What `edge0_0` redistributes of its connected route. -/
def OriginVc (N : Network) : Prop :=
  ∀ p, (N.routers[e00]!).bgp = some p → ∀ pol,
    (configAt snapshot e00).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol →
    ∀ x : Route, x.network = FatTree.dst → Connected x →
    Triple (Bgp.redistribute (configAt snapshot e00) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Originated z ∧ z.network = FatTree.dst) (fun _ => False)

/-- Facts about `N` the proof uses, besides `RoutersOk`. -/
structure NetFacts (N : Network) : Prop where
  routers : RoutersOk N
  step : N.stepCheck = true
  cfg : ∀ i : Fin N.size, N.routers[i].config = configAt snapshot i
  e00_lt : e00 < N.size
  role_e00 : ∀ i : Fin N.size, roleIn N i = .e00 ↔ i.val = e00
  origination : ∀ p, (N.routers[e00]!).bgp = some p →
    bgpOrigination (N.routers[e00]!).config p =
      [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)]
  fits : FitsVcs N
  origin : OriginVc N

/-- What `routerB` says, as propositions. -/
structure RouterSpec (N : Network) (r : Router) : Prop where
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ospfExport : r.ospfExport = none
  isisExport : r.isisExport = none
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ospfLocal : r.ospfLocal = #[]
  isisLocal1 : r.isisLocal1 = #[]
  isisLocal2 : r.isisLocal2 = #[]
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  addPath : r.addPathSessions = #[]
  keepsAdmin : r.config.keepsAdmin = true
  exportRib : r.config.exportBgpFromBgpRib = true
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ l.sender ≠ r.index ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
    linkRouteB r l.session.remoteIp = true
  base : ∀ y ∈ r.base, block y.network = true → r.index = e00 ∧ connectedB y = true
  role : roleOf r.config.hostname = .e00 ↔ r.index = e00

theorem routerB_spec {N : Network} {r : Router} (h : routerB N r = true) : RouterSpec N r := by
  unfold routerB at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.all_eq_true',
    decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
  refine ⟨?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_, ?_, ?_⟩
  · revert hb; cases r.bgp with
    | none => simp
    | some p => intro hb; simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hb; exact ⟨p, rfl, hb⟩
  · intro l hl
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h17 l hl
    exact ⟨a, b, c, d, e, f⟩
  · intro y hy hin
    rcases h18 y hy with h | h
    · simp [hin] at h
    · simpa using h
  · rw [← beq_iff_eq, h19, beq_iff_eq]

section
variable {N : Network}

theorem spec (H : NetFacts N) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ RouterSpec N N.routers[i] :=
  ⟨(H.routers i).1, routerB_spec (H.routers i).2⟩

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlockP block (PnOf N k) (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact keepsBlockP_empty

theorem connected_of_B {y : Route} (h : connectedB y = true) : Connected y := by
  simp only [connectedB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem net_of_block {x : Route} (h : block x.network = true) : x.network = FatTree.dst := by
  simpa [block] using h

theorem isBgp_of_learned {re : Regex} {d : Bool} {x : Route} (h : Learned re d x) :
    x.isBgpRoute = true := by
  obtain ⟨_, hg, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem isBgp_of_originated {x : Route} (h : Originated x) : x.isBgpRoute = true := by
  obtain ⟨hg, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem isBgp_of_P {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (h : P ρ x) : x.isBgpRoute = true := by
  cases ρ <;> first | exact absurd rfl hρ | exact isBgp_of_learned h

theorem getElem!_fin {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) :
    a[i]! = a[i] := by
  simp [h]

theorem blockRouter (H : NetFacts N) (v : Fin N.size) :
    BlockRouterP N block (PnOf N) (fun _ _ _ => False) N.routers[v] := by
  obtain ⟨hidx, S⟩ := spec H v
  have hcfg := H.cfg v
  refine { base := ?_, statics := by rw [S.statics]; simp, generated := by rw [S.gens]; simp,
           ospfLocal := by rw [S.ospfLocal]; simp, isisLocal1 := by rw [S.isisLocal1]; simp,
           isisLocal2 := by rw [S.isisLocal2]; simp,
           ospfOwn := by have := S.ospf; simp only [Fin.getElem_fin] at this; simp [OspfOwnP, this]
           isisOwn := by have := S.isis; simp only [Fin.getElem_fin] at this; simp [IsisOwnP, this]
           bgp := ?_ }
  · intro y hy hin
    obtain ⟨he, hc⟩ := S.base y hy hin
    show P (roleIn N _) y
    rw [hidx, (H.role_e00 v).mpr (hidx ▸ he)]
    exact Or.inl (connected_of_B hc)
  refine { announcements := by rw [S.ann]; simp, aggregates := ?_, origination := ?_,
           external := ?_, addPaths := ?_, generated := ?_, send := ?_ }
  · intro p hp
    obtain ⟨p', hp', _, hagg⟩ := S.bgp
    rw [hp] at hp'; cases hp'; rw [hagg]; simp
  · intro p hp name mech hmem pol hpol x hx hin
    by_cases hb : x.isBgpRoute = true
    · rw [redistribute_bgp hb]; intro y hy; cases hy
    · have hnet := net_of_block hin
      have hidx' : N.routers[v].index = v.val := hidx
      by_cases he : roleIn N v = .e00
      · have hv : v.val = e00 := (H.role_e00 v).mp he
        have hx' : P .e00 x := by
          have : PnOf N N.routers[v].index x := hx
          rwa [hidx', PnOf, he] at this
        rcases hx' with hc | ho
        · have hr : N.routers[e00]! = N.routers[v] := by
            rw [← hv]; exact getElem!_fin _ _ v.2
          have hp' : (N.routers[e00]!).bgp = some p := by rw [hr]; exact hp
          have hmem' := H.origination p hp'
          rw [hr] at hmem'
          rw [hmem'] at hmem
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Option.bind_some] at hpol
            rw [hcfg, hv] at hpol ⊢
            have ht := H.origin p hp' pol hpol x hnet hc
            exact fitsOptP_of_triple (triple_weaken ht fun z hz => by
              show P (roleIn N _) z
              rw [hidx', he]; exact Or.inr hz.1)
          · simp at hpol
        · exact absurd (isBgp_of_originated ho) hb
      · have : PnOf N N.routers[v].index x := hx
        rw [hidx', PnOf] at this
        exact absurd (isBgp_of_P he this) hb
  · intro ip s hmem; rw [S.ext] at hmem; simp at hmem
  · intro l hl k hk; exact (S.links l hl).2.2.1
  · intro l hl k hk; rw [(S.links l hl).2.2.2.1]; simp
  · intro l hl k hk x hx hin
    have hnet := net_of_block hin
    have hidx' : N.routers[v].index = v.val := hidx
    obtain ⟨hlt, -⟩ := S.links l hl
    have hk' : k = N.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
    have hkc : k.config = configAt snapshot l.sender := by
      rw [hk']; exact H.cfg ⟨l.sender, hlt⟩
    have hvc : N.routers[v].config = configAt snapshot v := hcfg
    have hF := H.fits v l hl x hnet
    rw [hidx', PnOf]
    rw [hvc]
    by_cases he : roleIn N l.sender = .e00
    · have hx' : P .e00 x := by rw [← he]; exact hx
      rcases hx' with hc | ho
      · exact sendFitsP_of_main hkc (triple_bgp_none hc.2.1)
          (fun _ => ⟨hc.2.2.1, hF.2.2 he hc⟩)
      · exact sendFitsP_of_bgp hkc (isBgp_of_originated ho) (hF.2.1 he ho)
    · exact sendFitsP_of_bgp hkc (isBgp_of_P he hx) (hF.1 he hx)

/-- The update of router `v` is its step, which succeeds. -/
theorem update_step (H : NetFacts N) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st :=
  update_ok N H.step v Y #[] (by simp)

/-- **Updates keep the invariant.** -/
theorem inv_update (H : NetFacts N) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv N w (Y w)) :
    Inv N v (N.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step H v Y
  rw [heq]
  have hidx : N.routers[v].index = v.val := (spec H v).1
  have hold : KeepsBlockP block (PnOf N N.routers[v].index) (N.states Y N.routers[v].index) :=
    states_keeps hY _
  have := step_blockP hst (blockRouter H v) hold (by simp) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  unfold Inv
  rw [← hidx]
  exact this

end

end FatTree.Guarded.K20.Trial
