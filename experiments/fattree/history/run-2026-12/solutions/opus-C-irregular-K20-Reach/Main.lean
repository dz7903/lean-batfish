import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of `reach`, from the verification conditions of the links
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-! ## Checks on the topology and the configurations -/

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-- The name of the redistribution policy of `edge0_0`'s network statements. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- What is checked of router `i`, by computation: nothing about the routes the links carry. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i && fwdRouterB r &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.isis.isNone && r.ospf.isNone &&
  r.announcements.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network)
    | none => false) &&
  r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && decide (l.sender ≠ i) &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    r.base.any (fun b => b.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !b.nonRouting)) &&
  (if roleAt i == .e00 then
     r.base.all (fun y => outsideB blk y.network ||
       (y.bgp.isNone && !y.generated && y.protocol == .connected)) &&
     r.base.any (fun y => y.network == FatTree.dst && !y.nonRouting) &&
     (match r.bgp with
      | some p => decide (bgpOrigination r.config p =
          [(some redistName, .redistribute), (none, .network)])
      | none => false)
   else r.base.all (outsideB blk ·.network)) &&
  decide (i < snapshot.configs.size) && uniqueHost snapshot (snapshot.configs[i]!).hostname &&
  r.config.hostname == (snapshot.configs[i]!).hostname

def allCheck : Bool :=
  network.stepCheck && (List.range network.size).all fun i => routerCheck i network.routers[i]!

theorem allCheck_ok : allCheck = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at h
  exact h.1

theorem routerCheck_ok (v : Fin network.size) : routerCheck v network.routers[v] = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v v.isLt
  rwa [getElem!_pos network.routers v.val v.isLt] at this

theorem roleAt_eq (v : Fin network.size) :
    roleAt v = roleOf network.routers[v].config.hostname := by
  simp [roleAt, getElem!_pos network.routers v.val v.isLt]

/-- The facts the check gives about router `v`. -/
structure RC (v : Fin network.size) : Prop where
  index : network.routers[v].index = v
  fwd : fwdRouterB network.routers[v] = true
  statics : network.routers[v].conditionalStatics.all (outsideB blk ·.network) = true
  generated : network.routers[v].vrf.generatedRoutes.all (outsideB blk ·.network) = true
  ospfLocal : network.routers[v].ospfLocal.all (outsideB blk ·.network) = true
  isisLocal1 : network.routers[v].isisLocal1.all (outsideB blk ·.network) = true
  isisLocal2 : network.routers[v].isisLocal2.all (outsideB blk ·.network) = true
  noIsis : network.routers[v].isis = none
  noOspf : network.routers[v].ospf = none
  announcements : network.routers[v].announcements.all (outsideB blk ·.network) = true
  bgp : ∃ p, network.routers[v].bgp = some p ∧ p.aggregates.all (outsideB blk ·.network) = true
  external : network.routers[v].externalPeers = #[]
  links : ∀ l ∈ network.routers[v].bgpLinks, l.sender < network.size ∧ l.sender ≠ v ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
    ∃ b ∈ network.routers[v].base, b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
      b.nonRouting = false
  base : roleAt v = .e00 →
    (∀ y ∈ network.routers[v].base, outsideB blk y.network = true ∨
      (y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected)) ∧
    (∃ y ∈ network.routers[v].base, y.network = FatTree.dst ∧ y.nonRouting = false) ∧
    (∃ p, network.routers[v].bgp = some p ∧ bgpOrigination network.routers[v].config p =
      [(some redistName, .redistribute), (none, .network)])
  baseOut : roleAt v ≠ .e00 → network.routers[v].base.all (outsideB blk ·.network) = true
  cfgSize : v.val < snapshot.configs.size
  unique : uniqueHost snapshot (snapshot.configs[v.val]!).hostname = true
  host : network.routers[v].config.hostname = (snapshot.configs[v.val]!).hostname

set_option maxRecDepth 4000 in
theorem rc (v : Fin network.size) : RC v := by
  have h := routerCheck_ok v
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
    Option.isNone_iff_eq_none, Array.isEmpty_iff, List.all_eq_true, Array.all_eq_true',
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨h1, h2, Array.all_eq_true'.mpr h3, Array.all_eq_true'.mpr h4, Array.all_eq_true'.mpr h5,
    Array.all_eq_true'.mpr h6, Array.all_eq_true'.mpr h7, h8, h9, Array.all_eq_true'.mpr h10,
    ?_, h12, ?_, ?_, ?_, h15, h16, h17⟩
  · revert h11; cases network.routers[v].bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · intro l hl
    have := h13 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.any_eq_true',
      beq_iff_eq, and_assoc] at this
    obtain ⟨a1, a2, a3, a4, a5, b, hb, a6, a7⟩ := this
    exact ⟨a1, fun h => a2 (by rw [h]), a3, a4, Array.all_eq_true'.mpr a5, b, hb, a6, a7⟩
  · intro he
    simp only [he, ite_true, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true',
      Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h14
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := h14
    refine ⟨fun y hy => ?_, ?_, ?_⟩
    · rcases hb1 y hy with h | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    · obtain ⟨y, hy, h1, h2⟩ := hb2; exact ⟨y, hy, h1, h2⟩
    · revert hb3; cases network.routers[v].bgp with
      | none => simp
      | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · intro he
    simp only [he, ite_false] at h14
    exact h14

/-! ## The configurations of the routers, and the conditions of their links -/

theorem network_eq : network = Network.ofSnapshot snapshot := by unfold network; rfl

theorem cfg_eq (u : Fin network.size) : network.routers[u].config = configAt snapshot u := by
  have hc : network.routers[u].config ∈ snapshot.configs := by
    have key : ∀ N, N = Network.ofSnapshot snapshot →
        ∀ i : Fin N.size, N.routers[i].config ∈ snapshot.configs := by
      intro N hN i; subst hN; exact config_mem_of_ofSnapshot snapshot i
    exact key network network_eq u
  have h := rc u
  have hj := h.cfgSize
  have hu := h.unique
  have hn := h.host
  rw [getElem!_pos snapshot.configs u.val hj] at hu hn
  rw [configAt_eq, getElem!_pos snapshot.configs u.val hj]
  exact config_eq_of_hostname snapshot hc hj hu hn

theorem getElem?_eq (u : Fin network.size) : network.routers[u.val]? = some network.routers[u] :=
  getElem?_pos network.routers u.val u.isLt

theorem mem_links (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    { sender := l.sender, receiver := v, session := l.session, label := labOf l.sender v } ∈ links ∧
    (roleAt l.sender = .e00 →
      { sender := l.sender, receiver := v, session := l.session, main := true,
        label := { src := .e00, dst := roleAt v, kind := .main } } ∈ links) := by
  have hv : network.routers[v.val]! = network.routers[v] := getElem!_pos network.routers v.val v.isLt
  constructor
  · simp only [links, List.mem_flatMap, List.mem_range]
    refine ⟨v, v.isLt, l, ?_, List.mem_cons_self⟩
    rw [hv]; exact Array.mem_toList_iff.mpr hl
  · intro he
    simp only [links, List.mem_flatMap, List.mem_range]
    refine ⟨v, v.isLt, l, ?_, ?_⟩
    · rw [hv]; exact Array.mem_toList_iff.mpr hl
    · simp [he]

/-- The condition of a link, from the table. -/
theorem link_vc (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (r : Route) (hr : r.network = FatTree.dst)
    (hpre : Pre (labOf l.sender v) r) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session r) True
      (Post (labOf l.sender v) l.session.remoteIp) (Err (labOf l.sender v)) :=
  hvc _ (mem_links v hl).1 r (fun p hp => by cases hp; exact hr) hpre

/-- The condition on the export of `edge0_0`'s main-RIB routes, from the table. -/
theorem main_vc (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (he : roleAt l.sender = .e00) (r : Route)
    (hr : r.network = FatTree.dst) (hb : r.bgp = none) (hg : r.generated = false) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session r) True
      (fun o => ∀ z, o = some z → PIn (roleAt v) z) (fun _ => True) :=
  hvc _ ((mem_links v hl).2 he) r (fun p hp => by cases hp; exact hr) ⟨hb, hg⟩

theorem labOf_kind (u v : Nat) : (labOf u v).kind = .keep ∨ (labOf u v).kind = .deliver := by
  simp only [labOf]; split <;> simp

theorem labOf_src (u v : Nat) : (labOf u v).src = roleAt u := rfl
theorem labOf_dst (u v : Nat) : (labOf u v).dst = roleAt v := rfl

/-- Every link keeps what it carries within the receiver's interface. -/
theorem keep_of_vc {lab : Lab} (hk : lab.kind = .keep ∨ lab.kind = .deliver) {ip : Ip}
    {x : EvalM (Option Route)} (ht : Triple x True (Post lab ip) (Err lab)) :
    Triple x True (fun o => ∀ z, o = some z → PIn lab.dst z) (fun _ => True) := by
  rcases hk with hk | hk
  · unfold Post Err at ht; rw [hk] at ht
    exact ht
  · unfold Post Err at ht; rw [hk] at ht
    exact triple_weaken ht fun z hz => hz.1

theorem pre_of {u v : Nat} {r : Route} (h : roleAt u ≠ .e00 → P (roleAt u) r)
    (he : roleAt u = .e00 → POrig r) : Pre (labOf u v) r := by
  rcases labOf_kind u v with hk | hk <;>
  · simp only [Pre, hk]
    rw [labOf_src]
    cases hu : roleAt u with
    | e00 => exact he hu
    | _ => exact h (by simp [hu]) |> fun h' => by rw [hu] at h'; exact h'

theorem e00_unique : ∀ i < network.size, roleAt i = .e00 → i = 300 := by native_decide

theorem e00_lt : 300 < network.size := by native_decide

theorem roleAt_e00 : roleAt 300 = .e00 := by native_decide

theorem isBgp_of_P {u : Nat} {x : Route} (hu : roleAt u ≠ .e00) (hx : P (roleAt u) x) :
    x.isBgpRoute = true := by
  cases h : roleAt u with
  | e00 => exact absurd h hu
  | a0 | core | aggr =>
    rw [h] at hx
    obtain ⟨⟨a, ha, -⟩, hg⟩ := hx
    simp [Route.isBgpRoute, ha, hg]
  | edge =>
    rw [h] at hx
    obtain ⟨⟨a, ha⟩, hg⟩ := hx
    simp [Route.isBgpRoute, ha, hg]

theorem isBgp_of_orig {x : Route} (hx : POrig x) : x.isBgpRoute = true := by
  obtain ⟨⟨a, ha, -⟩, hg, -⟩ := hx
  simp [Route.isBgpRoute, ha, hg]

theorem P_of_PIn {d : Role} {z : Route} (h : PIn d z) : P d z := by
  cases d with
  | e00 => exact Or.inr h
  | _ => exact h

/-- What a router sends over a link fits the receiver's interface. -/
theorem send_fits (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {k : Router} (hk : network.routers[l.sender]? = some k)
    (x : Route) (hx : P (roleAt l.sender) x) (hin : InBlock blk x) :
    SendFitsP blk (PIn (roleAt v)) k l.session.reverse network.routers[v].config l.session x := by
  have hs := (rc v).links l hl
  have hku : k = network.routers[(⟨l.sender, hs.1⟩ : Fin network.size)] := by
    rw [getElem?_eq ⟨l.sender, hs.1⟩] at hk; exact (Option.some.inj hk).symm
  have hcu : k.config = configAt snapshot l.sender := hku ▸ cfg_eq ⟨l.sender, hs.1⟩
  rw [cfg_eq v]
  have hnet : x.network = FatTree.dst := inBlock_iff.mp hin
  by_cases he : roleAt l.sender = .e00
  · rw [he] at hx
    rcases hx with ⟨hb, hg, -⟩ | ho
    · exact sendFitsP_of_main hcu (triple_bgp_none hb)
        (fun _ => ⟨hg, main_vc hvc v hl he x hnet hb hg⟩)
    · exact sendFitsP_of_bgp hcu (isBgp_of_orig ho) (keep_of_vc (labOf_kind _ _)
        (link_vc hvc v hl x hnet (pre_of (fun h => absurd he h) (fun _ => ho))))
  · exact sendFitsP_of_bgp hcu (isBgp_of_P he hx) (keep_of_vc (labOf_kind _ _)
      (link_vc hvc v hl x hnet (pre_of (fun _ => hx) (fun h => absurd h he))))

/-! ## The redistribution at `edge0_0` -/

set_option maxHeartbeats 0 in
/-- `edge0_0` originates the destination from its connected route (by the solver's tactic). -/
theorem redist_vc (p : BgpProcess) (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hg : x.generated = false) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 300) p
      ((configAt snapshot 300).routingPolicies.find? redistName).get!
      .redistribute x) True (fun o => ∃ y, o = some y ∧ POrig y) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := x
  simp only at hn hb hg hp
  subst hn hb hg hp
  route_vc [Bgp.redistribute, configAt, POrig, FatTree.dst, redistName, down, Bgp.fromMainRib,
    Option.isSome_none, Option.map_some, Option.map_none, Route.isBgpRoute]

/-- The origination at `edge0_0`: from its connected route, its own BGP route; from a BGP route,
nothing. -/
theorem origin_e00 (v : Fin network.size) (he : roleAt v = .e00) (p : BgpProcess)
    (hp : network.routers[v].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hx : P .e00 x) (hin : InBlock blk x) :
    FitsOptP blk POrig (Bgp.redistribute network.routers[v].config p pol mech x) := by
  rcases hx with ⟨hb, hg, hpr⟩ | ho
  · obtain ⟨-, -, p', hp', ho'⟩ := (rc v).base he
    rw [hp] at hp'; cases hp'
    rw [ho'] at hnm
    have hv : v.val = 300 := e00_unique v v.isLt he
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      have hc := cfg_eq v
      rw [hv] at hc
      rw [hc] at hpol ⊢
      have ht := redist_vc p x (inBlock_iff.mp hin) hb hg hpr
      rw [hpol, Option.get!_some] at ht
      exact fitsOptP_of_triple (triple_weaken ht fun z hz => hz)
    · simp at hpol
  · intro y hy
    rw [redistribute_bgp (isBgp_of_orig ho)] at hy
    cases hy

def Pn (i : Nat) : Route → Prop := P (roleAt i)

/-- The conditions of `step_blockP` at router `v`. -/
theorem blockRouterP (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size) :
    BlockRouterP network blk Pn (fun _ _ _ => False) network.routers[v] := by
  have h := rc v
  have hidx : network.routers[v].index = v := h.index
  refine ⟨?_, h.statics, h.generated, h.ospfLocal, h.isisLocal1, h.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy
    rw [hidx]
    by_cases he : roleAt v = .e00
    · rcases (h.base he).1 y hy with ho | hc
      · exact fitsP_of_outside (outside_of_outsideB ho)
      · intro _
        show P (roleAt v) y
        rw [he]; exact Or.inl hc
    · exact fitsP_of_outside (outside_of_outsideB (Array.all_eq_true'.mp (h.baseOut he) y hy))
  · have h1 := h.noOspf; simp only [Fin.getElem_fin] at h1; simp [OspfOwnP, h1]
  · have h1 := h.noIsis; simp only [Fin.getElem_fin] at h1; simp [IsisOwnP, h1]
  · obtain ⟨p0, hp0, hagg⟩ := h.bgp
    refine ⟨h.announcements, fun p hp => by rw [hp0] at hp; cases hp; exact hagg, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp name mech hnm pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases he : roleAt v = .e00
      · have hx' : P .e00 x := he ▸ hx
        intro y hy hyin
        have := origin_e00 v he p hp name mech hnm pol hpol x hx' hin y hy hyin
        show P (roleAt v) y
        rw [he]; exact Or.inr this
      · intro y hy
        rw [redistribute_bgp (isBgp_of_P he hx)] at hy
        cases hy
    · intro ip s hs
      rw [h.external] at hs
      simp at hs
    · intro l hl k _
      exact ((h.links l hl).2.2).1
    · intro l hl k _
      exact ((h.links l hl).2.2.2.2).1
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (send_fits hvc v hl hk x hx hin).mono fun z hz => P_of_PIn hz

/-! ## The invariant -/

def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP blk (Pn v) X ∧ AllFwd X

theorem allFwd_empty : AllFwd {} := by
  intro y hy
  simp [RouterState.routes] at hy

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (Pn k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i hk; exact hY ⟨k, hk⟩
  · exact ⟨keepsBlockP_empty, allFwd_empty⟩

theorem update_eq (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (by rw [hx]; simp)

theorem inv_update (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq]
  have hidx : network.routers[v].index = v := (rc v).index
  have hk := step_blockP hst (blockRouterP hvc v) (states_inv hY _).1
    (fun a ha => by rw [hx] at ha; simp at ha)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [hidx] at hk
  exact ⟨hk, step_fwd hst (rc v).fwd (fun k => (states_inv hY k).2)
    (fun a ha => by rw [hx] at ha; simp at ha)⟩

end FatTree.Irregular.K20.Sol
