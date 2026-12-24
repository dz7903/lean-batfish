import experiments.fattree.runs.trial.Defs
import LeanBatfishLib.Lemmas.Model.StepOk
import LeanBatfishLib.Smt.Links
import LeanBatfishLib.Lemmas.Routing.BgpRoutes
import LeanBatfishLib.Lemmas.Forwarding.Resolution

/-!
# The invariant: every router keeps the destination's block in its interface

The structural facts about the network (no OSPF or IS-IS, which routes are outside the block,
sessions) are Boolean checks on the topology and the configurations (`routerCheck`), decided by
`native_decide` once for the network. What a BGP link does to a route comes from the
verification conditions of the link table (`table`), proved by the solver.
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The destination's block. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The interface of router `i`. -/
def Pv (N : Network) (i : Nat) : Route → Prop := Intf (kindAt N i)

/-- The shortest routes of router `i`. -/
def Sv (N : Network) (i : Nat) : Route → Prop := Short (kindAt N i)

/-- A connected route that covers the address `ip`, never beaten in the main RIB. -/
def covers (b : Route) (ip : Ip) : Bool :=
  !b.nonForwarding && !b.nonRouting && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make ip b.network.len

/-- The checks on router `v`, about the topology and the configurations. -/
def routerCheck (N : Network) (v : Nat) : Bool :=
  let r := N.routers[v]!
  r.index == v && N.routerOkB r && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.ospf.isNone && r.isis.isNone &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  (if kindAt N v == .e0 then r.base.all (fun y => outsideB block y.network ||
      (y.bgp.isNone && !y.generated))
    else r.base.all (outsideB block ·.network)) &&
  r.announcements.all (outsideB block ·.network) &&
  r.externalPeers.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  (r.bgpLinks.toList.map (·.sender)).Nodup &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any (covers · l.session.remoteIp) &&
    r.bgpLinks.all (fun l' => l'.sender == l.sender || l'.session.remoteIp != l.session.remoteIp))

/-- The checks on every router. -/
def netCheck (N : Network) : Bool :=
  N.stepCheck && (List.range N.size).all (routerCheck N)

section
variable {N : Network} (hN : netCheck N = true)
include hN

theorem stepCheck_of : N.stepCheck = true := by
  simp only [netCheck, Bool.and_eq_true] at hN; exact hN.1

theorem routerCheck_of (v : Fin N.size) : routerCheck N v = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hN
  exact hN.2 v v.isLt

end

theorem getElem!_fin {N : Network} (v : Fin N.size) : N.routers[(v : Nat)]! = N.routers[v] := by
  simp [getElem!_pos, v.isLt]

/-- The facts of `routerCheck`, as propositions. -/
structure RouterFacts (N : Network) (v : Fin N.size) : Prop where
  index : N.routers[v].index = v
  ospfLinks : N.routers[v].ospfLinks = #[]
  isisLinks : N.routers[v].isisLinks = #[]
  ospf : N.routers[v].ospf = none
  isis : N.routers[v].isis = none
  statics : N.routers[v].conditionalStatics.all (outsideB block ·.network) = true
  generated : N.routers[v].vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : N.routers[v].ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : N.routers[v].isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : N.routers[v].isisLocal2.all (outsideB block ·.network) = true
  baseE0 : kindAt N v = .e0 → ∀ y ∈ N.routers[v].base, outsideB block y.network = true ∨
    (y.bgp = none ∧ y.generated = false)
  base : kindAt N v ≠ .e0 → N.routers[v].base.all (outsideB block ·.network) = true
  announcements : N.routers[v].announcements.all (outsideB block ·.network) = true
  external : N.routers[v].externalPeers = #[]
  exportBgp : N.routers[v].config.exportBgpFromBgpRib = true
  bgp : ∃ p, N.routers[v].bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  senders : (N.routers[v].bgpLinks.toList.map (·.sender)).Nodup
  links : ∀ l ∈ N.routers[v].bgpLinks, l.sender < N.size ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    (∃ b ∈ N.routers[v].base, covers b l.session.remoteIp = true) ∧
    ∀ l' ∈ N.routers[v].bgpLinks, l'.sender ≠ l.sender → l'.session.remoteIp ≠ l.session.remoteIp

theorem routerFacts {N : Network} (hN : netCheck N = true) (v : Fin N.size) : RouterFacts N v := by
  have h := routerCheck_of hN v
  simp only [routerCheck, getElem!_fin, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, hb, ha, he, hx, hp, hs, hl⟩ := h
  refine ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ha, he, hx, ?_, hs, ?_⟩
  · intro hk y hy
    rw [hk] at hb
    simp only [beq_self_eq_true, ↓reduceIte, Array.all_eq_true', Bool.or_eq_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
    exact hb y hy
  · intro hk
    rw [if_neg hk] at hb; exact hb
  · split at hp
    · rename_i p hp'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact ⟨p, hp', hp⟩
    · cases hp
  · intro l hlm
    simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Array.any_eq_true', Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hl
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hl l hlm
    exact ⟨h1, h2, Array.all_eq_true.mpr fun i hi => h3 _ (Array.getElem_mem hi), h4,
      fun l' hl' hne => (h5 l' hl').resolve_left hne⟩


theorem triple_conseq {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → R a) (hE : ∀ m, E m → F m) : Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

theorem mem_links_inv {N : Network} {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (m : Bool) (hm : m = true → kindAt N l.sender = .e0) :
    ({ sender := l.sender, receiver := v, session := l.session, main := m,
       label := ⟨kindAt N l.sender, kindAt N v, false, m⟩ } : LinkSpec Label) ∈ (table N).links := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr v.isLt, ?_⟩)
  rw [getElem!_fin]
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  cases m with
  | false => exact List.mem_cons_self
  | true =>
    have := hm rfl
    simp [this]

/-- What a link carries of a route in the sender's interface fits the receiver's interface, and
comes from the sender's address. -/
theorem transfer_inv {N : Network} (hvc : ∀ l ∈ (table N).links, (table N).Vc l) {v : Fin N.size}
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {x : Route} (hx : x.network = FatTree.dst)
    (hb : x.bgp.isSome = true) (hP : Pv N l.sender x) :
    Triple (transfer (N.routers[l.sender]!).config N.routers[v].config l.session x) True
      (fun o => ∀ z, o = some z → Pv N v z ∧ fromIp z l.session.remoteIp) (fun _ => True) := by
  have h := hvc _ (mem_links_inv hl false (by simp)) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp, hx]) ⟨by simp [hb], by simpa [Pv] using hP⟩
  simp only [table, xfer, getElem!_fin] at h
  exact triple_conseq h (fun o ho => by simpa [Post, Pv] using ho) (fun _ _ => trivial)

theorem transferMain_inv {N : Network} (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
    {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hk : kindAt N l.sender = .e0) {x : Route} (hx : x.network = FatTree.dst)
    (hP : Pv N l.sender x) :
    Triple (transferMain (N.routers[l.sender]!).config N.routers[v].config l.session x) True
      (fun o => ∀ z, o = some z → Pv N v z ∧ fromIp z l.session.remoteIp) (fun _ => True) := by
  have h := hvc _ (mem_links_inv hl true (fun _ => hk)) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp, hx]) ⟨by simp, by simpa [Pv] using hP⟩
  simp only [table, xfer, getElem!_fin] at h
  exact triple_conseq h (fun o ho => by simpa [Post, Pv] using ho) (fun _ _ => trivial)


theorem intf_generated {k : Kind} {x : Route} (h : Intf k x) : x.generated = false := by
  cases k <;> simp only [Intf, Base, OriginRoute] at h
  · exact h.1
  all_goals exact h.1.2.2.1

theorem intf_bgp {k : Kind} (hk : k ≠ .e0) {x : Route} (h : Intf k x) : x.isBgpRoute = true := by
  cases k <;> simp only [Intf, Base] at h
  all_goals first
    | exact absurd rfl hk
    | (obtain ⟨_, _, hg, a, ha, _⟩ := h.1; simp [Route.isBgpRoute, ha, hg])

theorem states_fin {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v = Y v := by
  simp [Network.states, v.isLt]

/-- The route a router's origination makes of a route of its main RIB fits its interface: for
the origin, by the solver on its configuration (`OriginOk`); for the others, which hold only BGP
routes, origination makes nothing. -/
def OriginOk (N : Network) : Prop :=
  ∀ v : Fin N.size, kindAt N v = .e0 → ∀ p, N.routers[v].bgp = some p → ∀ name mech,
    (name, mech) ∈ bgpOrigination N.routers[v].config p → ∀ pol,
    name.bind N.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, Intf .e0 x → x.network = FatTree.dst →
    FitsOptP block (Intf .e0) (Bgp.redistribute N.routers[v].config p pol mech x)

theorem inBlock_iff {x : Route} : InBlock block x ↔ x.network = FatTree.dst := by
  simp [InBlock, block]

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (horig : OriginOk N)

include hvc in
/-- What a neighbor sends of a route in its interface fits the receiver's interface. -/
theorem sendFits {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) {x : Route} (hx : Pv N l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Pv N v) k l.session.reverse N.routers[v].config l.session x := by
  have hcfg : k.config = (N.routers[l.sender]!).config := by
    simp [getElem!_def, hk]
  have hnet := inBlock_iff.mp hin
  refine sendFitsP_of_main hcfg ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact triple_conseq (transfer_inv hvc hl hnet (by simp [hb]) hx)
        (fun o h z hz => (h z hz).1) (fun _ h => h)
  · intro hnb
    by_cases hk0 : kindAt N l.sender = .e0
    · exact ⟨intf_generated hx, triple_conseq (transferMain_inv hvc hl hk0 hnet hx)
        (fun o h z hz => (h z hz).1) (fun _ h => h)⟩
    · rw [intf_bgp hk0 hx] at hnb; cases hnb

end

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (horig : OriginOk N)

/-- Nothing comes from outside the network. -/
def noMenu : Nat → Ip → Route → Prop := fun _ _ _ => False

include hN hvc horig in
theorem blockRouter (v : Fin N.size) :
    BlockRouterP N block (Pv N) noMenu N.routers[v] := by
  have F := routerFacts hN v
  have hidx := F.index
  obtain ⟨p, hp, hagg, _⟩ := F.bgp
  refine ⟨?_, F.statics, F.generated, F.ospfLocal, F.isisLocal1, F.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hidx]
    by_cases hk : kindAt N v = .e0
    · rcases F.baseE0 hk y hy with h | ⟨hb, hg⟩
      · exact absurd hin (outside_of_outsideB h)
      · simp only [Pv, hk, Intf, OriginRoute]; exact ⟨hg, Or.inl hb⟩
    · exact absurd hin (outside_of_outsideB (Array.all_eq_true'.mp (F.base hk) y hy))
  · simp only [OspfOwnP]; rw [F.ospf]; trivial
  · simp only [IsisOwnP]; rw [F.isis]; trivial
  · refine ⟨F.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'; rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hmem pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases hk : kindAt N v = .e0
      · rw [hp] at hp'; cases hp'
        simp only [Pv, hk] at hx ⊢
        exact horig v hk p hp name mech hmem pol hpol x hx (inBlock_iff.mp hin)
      · rw [redistribute_bgp (intf_bgp hk hx)]
        intro y hy; cases hy
    · intro ip s hs; rw [F.external] at hs; simp at hs
    · intro l hl k _; exact (F.links l hl).2.1
    · intro l hl k _; exact (F.links l hl).2.2.1
    · intro l hl k hk x hx hin
      rw [hidx]
      exact sendFits hvc hl hk hx hin

include hN hvc horig in
/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ w : Fin N.size, KeepsBlockP block (Pv N w) (Y w)) :
    KeepsBlockP block (Pv N v) (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N (stepCheck_of hN) v Y #[] (by simp)
  rw [heq]
  have F := routerFacts hN v
  have h := step_blockP hst (blockRouter hN hvc horig v) (by rw [F.index, states_fin]; exact hY v)
    (by intro a ha; simp at ha) (by rw [F.ospfLinks]; simp) (by rw [F.isisLinks]; simp)
    (by
      intro l hl
      have hs := (F.links l hl).1
      have : N.states Y l.sender = Y ⟨l.sender, hs⟩ := by simp [Network.states, hs]
      rw [this]; exact hY _)
  rwa [F.index] at h

end
end FatTree.PlainVF
