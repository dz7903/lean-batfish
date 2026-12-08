import experiments.fattree.spec.Spec
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Links
import experiments.fattree.«reference-c».Lemmas

/-!
# R and RF from symbolic interfaces, for any fat tree that meets the conditions

The CB-graph of the computed reference proofs (`experiments/fattree/reference/Reach/`),
with route sets replaced by symbolic interfaces. The invariant is that every router `i` keeps the
destination in its interface `P i : Route → Prop` (`KeepsBlockP`) and every route is usable for
forwarding. The predicates and the CB-graph are those of the reference:

* `conn`, the router resolves the addresses of its BGP neighbors; `orig`, the origin's main RIB
  has its connected route to the destination; `reach`, the router selects a route to the
  destination that it advertises.
* CB-roots: `conn` at every router; `orig` at the origin; `reach` at the origin, given its
  `orig`.
* CB-edges: `reach` over each link `u → v` of a given list `E`, given `v`'s `conn`.

What the proof needs (`Checks`) splits in two. The facts that do not mention routes are
Boolean checks on the network (`netOk`, `originOk`, `destOk`), as in the reference. The facts
about every route of an interface are `Prop`s: the conditions of `step_blockP` for each router
(`BlockRouterP`), what the interfaces say of the origin's routes and of the other routers'
routes, and, for each CB-edge, that every route of the sender's interface gets through the
link with the sender's address as next hop (`LinkReach`). A network proves them by symbolic
verification conditions of its links, one per link.
-/

namespace FatTree.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block of the invariant: the destination. -/
def block (p : Prefix) : Bool := decide (p = dst)

/-- No peers outside the network. -/
def menu : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- The predicates of a router. -/
inductive Fact where
  | conn
  | orig
  | reach
  deriving DecidableEq, Repr, Hashable

variable (N : Network)

/-- The origin: `edge0_0`. -/
def origin? : Option (Fin N.size) := N.find? "edge0_0"

/-! ## The Boolean checks -/

/-- A neighbor's address resolves through a connected route of the router. -/
def connOk (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun y => !y.nonRouting &&
    (List.range 33).any fun len =>
      if h : len < 33 then decide (y.network = Prefix.make l.session.remoteIp ⟨len, h⟩) else false

/-- No policy sets distances, and BGP routes learned over sessions have positive distances, so
a router's BGP candidates are never its connected routes. -/
def adminOk (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.bgpLinks.all fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)

/-- The origin's connected route to the destination wins its main RIB, and its redistribution
gives a BGP route to the destination, which it advertises from its BGP RIB. -/
def originOk (r : Router) : Bool :=
  (r.base.any fun y => y.network == dst) &&
  (r.base.all fun y => y.network != dst ||
    (y.admin == 0 && y.metric == 0 && !y.nonRouting &&
      match r.bgp with
      | some p =>
        (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech y with
            | .ok (some z) => z.network == dst
            | _ => false
          | none => false
      | none => false)) &&
  r.config.exportBgpFromBgpRib

/-- A router that is not the origin offers its main RIB no route to the destination but BGP's,
and selects one best path. -/
def destOk (r : Router) : Bool :=
  r.base.all (outsideB block ·.network) &&
  match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => false

/-- The checks on the network as a whole. -/
def netOk : Bool :=
  N.stepCheck &&
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => r.index == i && fwdRouterB r && connOk r && adminOk r &&
        r.bgpLinks.all fun l => l.sender != i
    | none => true

/-- The origin exists and passes `originOk`. -/
def originCheck : Bool :=
  match origin? N with
  | some o => originOk N.routers[o]
  | none => false

/-! ## The CB-graph -/

/-- The CB-roots: `conn` everywhere; `orig`, and `reach` from it, at the origin. -/
def roots : List (Root N.size Fact) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
  match origin? N with
  | some o => [{ router := o, concl := .orig }, { router := o, own := [.orig], concl := .reach }]
  | none => []

/-- The CB-edges: `reach` over each link `(u, v)` of `E`, given the router's `conn`. -/
def edges (E : List (Nat × Nat)) : List (Edge N.size Fact) :=
  E.filterMap fun (u, v) =>
    if hu : u < N.size then
      if hv : v < N.size then
        some { src := ⟨u, hu⟩, prem := .reach, dst := ⟨v, hv⟩, own := [.conn], concl := .reach }
      else none
    else none

/-! ## The conditions on routes -/

/-- Over session `l` of router `v` from router `u`, every route of `Pu` for the destination
that is no connected route gets through, with `u`'s address as next hop. -/
def LinkReach (u v : Router) (l : BgpLink) (Pu : Route → Prop) : Prop :=
  ∀ b, Pu b → b.network = dst → (b.nonRouting = true ∨ b.admin ≠ 0) →
    ∃ e, Bgp.exportRoute u.config l.session.reverse b = .ok (some e) ∧
      ∃ z, Bgp.importRoute v.config l.session e = .ok (some z) ∧
        z.nextHop = .ip l.session.remoteIp ∧ z.protocol ≠ .aggregate ∧ z.network = dst

/-- The conditions of a CB-edge over the link `u → v`. -/
def EdgeOk (P : Nat → Route → Prop) (u v : Fin N.size) : Prop :=
  u ≠ v ∧ destOk N.routers[v] = true ∧
  (∀ b, P v b → b.network = dst → b.nonRouting = false) ∧
  ∃ l ∈ N.routers[v].bgpLinks, l.sender = u.val ∧ (∃ pu, N.routers[u].bgp = some pu) ∧
    l.session.reverse.additionalPaths = false ∧ LinkReach N.routers[u] N.routers[v] l (P u)

/-- What the proof relies on: the checks on the network and on the origin, the conditions of
`step_blockP` at every router, and those of the CB-edges `E`. -/
structure Checks (P : Nat → Route → Prop) (E : List (Nat × Nat)) : Prop where
  net : netOk N = true
  origin : ∀ o, origin? N = some o → originOk N.routers[o] = true ∧
    ∀ b, P o b → b.network = dst →
      b.bgp.map (·.receivedFrom) = some .self ∨ (b.nonRouting = false ∧ b.admin = 0)
  block : ∀ i : Fin N.size, BlockRouterP N block P menu N.routers[i]
  edgeOk : ∀ uv ∈ E, ∀ (hu : uv.1 < N.size) (hv : uv.2 < N.size), EdgeOk N P ⟨uv.1, hu⟩ ⟨uv.2, hv⟩

variable {N} {P : Nat → Route → Prop} {E : List (Nat × Nat)}

/-! ## The conditions of `step_blockP` from Boolean checks and conditions on routes -/

/-- The conditions of `BlockRouterP` that do not mention routes, for a router without OSPF and
IS-IS: its routes other than BGP's and its base routes are outside the block, and the sessions
it receives on carry no additional paths and generate nothing in the block. -/
def blockOk (r : Router) : Bool :=
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network)
    | none => true) &&
  r.bgpLinks.all fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)

/-- The conditions of `step_blockP` at router `r` (with index `i`): the Boolean ones, and those
on the routes of the interfaces, its base routes, redistribution, and what each neighbor
sends. No peer outside the network sends anything (`menu`). -/
theorem blockRouterP_of {r : Router} {i : Nat} (hidx : r.index = i) (hb : blockOk r = true)
    (hbase : ∀ y ∈ r.base, FitsP block (P i) y)
    (horig : ∀ p, r.bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination r.config p →
      ∀ pol, name.bind r.config.routingPolicies.find? = some pol →
      ∀ x, P i x → InBlock block x → FitsOptP block (P i) (Bgp.redistribute r.config p pol mech x))
    (hsend : ∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
        SendFitsP block (P i) k l.session.reverse r.config l.session x) :
    BlockRouterP N block P menu r := by
  subst hidx
  simp only [blockOk, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hstat, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hann⟩, hagg⟩, hlinks⟩ := hb
  have hl : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true := by
    intro l hl
    have := Array.all_eq_true'.mp hlinks l hl
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this
  refine ⟨hbase, hstat, hgen, hol, hi1, hi2, ?_, ?_, ⟨hann, ?_, horig, ?_, ?_, ?_, hsend⟩⟩
  · unfold OspfOwnP
    rw [Option.isNone_iff_eq_none.mp hospf]
    exact trivial
  · unfold IsisOwnP
    rw [Option.isNone_iff_eq_none.mp hisis]
    exact trivial
  · intro p hp
    rw [hp] at hagg
    exact hagg
  · intro _ _ _ _ hx
    exact hx.elim
  · exact fun l hl' _ _ => (hl l hl').1
  · exact fun l hl' _ _ => (hl l hl').2

/-- Redistribution never takes the routes of an interface of BGP routes. -/
theorem orig_of_bgp {r : Router} {i : Nat} (h : ∀ x, P i x → x.isBgpRoute = true) :
    ∀ p, r.bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination r.config p →
      ∀ pol, name.bind r.config.routingPolicies.find? = some pol →
      ∀ x, P i x → InBlock block x → FitsOptP block (P i) (Bgp.redistribute r.config p pol mech x) := by
  intro p _ _ _ _ pol _ x hx _ y hy
  rw [LeanBatfish.Smt.redistribute_bgp (h x hx)] at hy
  cases hy

/-- Base routes outside the block fit any interface. -/
theorem base_outside {r : Router} {Q : Route → Prop}
    (h : r.base.all (outsideB block ·.network) = true) : ∀ y ∈ r.base, FitsP block Q y :=
  fun y hy => fitsP_of_outside (outside_of_outsideB (Array.all_eq_true'.mp h y hy))

open Std.WP in
/-- A triple about each route of `Pu` on a link gives `LinkReach`. -/
theorem linkReach_of {u v : Router} {cu cv : Configuration} {l : BgpLink} {Pu Pv : Route → Prop}
    (hu : u.config = cu) (hv : v.config = cv)
    (ht : ∀ b, Pu b → (b.nonRouting = true ∨ b.admin ≠ 0) →
      Triple (LeanBatfish.Smt.transfer cu cv l.session b) True
        (fun o => ∃ z, o = some z ∧ Pv z ∧ z.nextHop = .ip l.session.remoteIp ∧
          z.protocol ≠ .aggregate) (fun _ => False))
    (hPv : ∀ z, Pv z → z.network = dst) :
    LinkReach u v l Pu := by
  intro b hb _ hrt
  obtain ⟨e, he, z, hz, hPz, hnh, hpr⟩ := LeanBatfish.Smt.through_of_triple (ht b hb hrt)
  rw [hu, hv]
  exact ⟨e, he, z, hz, hnh, hpr, hPv z hPz⟩

/-- What `netOk` says of each router. -/
theorem router_of_netOk (h : netOk N = true) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧ connOk N.routers[i] = true ∧
      adminOk N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) := by
  simp only [netOk, Bool.and_eq_true] at h
  obtain ⟨_, hall⟩ := h
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr i.isLt)
  rw [Array.getElem?_eq_getElem i.isLt] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq] at h1
  obtain ⟨⟨⟨⟨hidx, hfwd⟩, hconn⟩, hadm⟩, hself⟩ := h1
  exact ⟨hidx, hfwd, hconn, hadm, hself⟩

/-- The invariant: the router's routes for the destination are in its interface, and every
route is usable for forwarding. -/
def Inv (P : Nat → Route → Prop) (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlockP block (P i.val) x ∧ AllFwd x

/-- Route `b`, a best path of router `r` in state `x`, is one `r` advertises: it is active in
the main RIB, or it is `r`'s own and `r` advertises from its BGP RIB. -/
def Sendable (r : Router) (x : RouterState) (b : Route) : Prop :=
  (Rib.ofRoutes x.main).isActive b = true ∨
    (b.bgp.map (·.receivedFrom) = some .self ∧ r.config.exportBgpFromBgpRib = true)

variable (N) in
/-- The predicates. -/
def Q (i : Fin N.size) : Fact → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[i].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ N.routers[i].base, y.network = dst ∧ y ∈ x.main
  | .reach, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ Sendable N.routers[i] x b ∧
      (b.nonRouting = true ∨ 1 ≤ b.admin)

section Steps

theorem Checks.router (hc : Checks N P E) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧ connOk N.routers[i] = true ∧
      adminOk N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) :=
  router_of_netOk hc.net i

theorem Checks.stepCheck (hc : Checks N P E) : N.stepCheck = true := by
  have h := hc.net
  simp only [netOk, Bool.and_eq_true] at h
  exact h.1

theorem states_fin (Y : N.system.States) (k : Fin N.size) : N.states Y k = Y k :=
  dite_eq_left_of_eq_true (eq_true k.isLt)

theorem inv_empty (k : Nat) : KeepsBlockP block (P k) {} ∧ AllFwd {} :=
  ⟨keepsBlockP_empty, by simp [AllFwd, Every, RouterState.routes]⟩

theorem states_inv {Y : N.system.States} (hY : ∀ k, Inv P k (Y k)) (k : Nat) :
    KeepsBlockP block (P k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  by_cases hk : k < N.size
  · rw [show N.states Y k = Y ⟨k, hk⟩ from dite_eq_left_of_eq_true (eq_true hk)]
    exact hY ⟨k, hk⟩
  · rw [show N.states Y k = {} from dite_eq_right_of_eq_false (eq_false hk)]
    exact inv_empty k

/-- An update: the result of the router's step, within the invariant. -/
theorem Checks.step (hc : Checks N P E) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k, Inv P k (Y k)) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update i Y #[] = st ∧ Inv P i st := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc.stepCheck i Y #[] (by simp)
  refine ⟨st, hst, heq, ?_⟩
  obtain ⟨hidx, hfwd, _, _, _⟩ := hc.router i
  have hS := states_inv hY
  refine ⟨?_, step_fwd hst hfwd (fun k => (hS k).2) (by simp)⟩
  have := step_blockP hst (hc.block i) (hS _).1 (by simp) (fun l _ => (hS _).1)
    (fun l _ => (hS _).1) (fun l _ => (hS _).1)
  rwa [hidx] at this

/-- A best path of a router for the destination is in its interface. -/
theorem mem_P_of_best {i : Fin N.size} {x : RouterState} (hx : Inv P i x) {b : Route}
    (hb : b ∈ x.bgpBest) (hbn : b.network = dst) : P i.val b :=
  hx.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

end Steps

section VCs

/-- The CB-root `conn`. -/
theorem conn_update (hc : Checks N P E) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k, Inv P k (Y k)) : Q N i .conn (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step i Y hY
  rw [heq]
  intro l hl
  obtain ⟨_, _, hconn, _⟩ := hc.router i
  obtain ⟨y0, hy0, hy⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp hconn l hl)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at hy
  obtain ⟨hnr, len, hlen, hnet⟩ := hy
  rw [dite_eq_left_of_eq_true (eq_true hlen), decide_eq_true_eq] at hnet
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf := hinv.2.tables.1
  rw [hmain] at hf ⊢
  exact resolves_of_offered (by simp only [Fin.getElem_fin] at hy0; simp [hy0]) hnr hlen hnet hf

/-- What the check says of the origin. -/
theorem Checks.originFacts (hc : Checks N P E) {o : Fin N.size} (ho : origin? N = some o) :
    (∃ y ∈ N.routers[o].base, y.network = dst) ∧
    (∀ y ∈ N.routers[o].base, y.network = dst →
      y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false ∧
      ∃ p, N.routers[o].bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination N.routers[o].config p ∧
        ∃ pol, name.bind N.routers[o].config.routingPolicies.find? = some pol ∧
          ∃ z, Bgp.redistribute N.routers[o].config p pol mech y = .ok (some z) ∧ z.network = dst) ∧
    N.routers[o].config.exportBgpFromBgpRib = true ∧
    (∀ b, P o b → b.network = dst →
      b.bgp.map (·.receivedFrom) = some .self ∨ (b.nonRouting = false ∧ b.admin = 0)) := by
  obtain ⟨h, hP⟩ := hc.origin o ho
  simp only [originOk, Bool.and_eq_true] at h
  obtain ⟨⟨hex, hall⟩, hexp⟩ := h
  refine ⟨?_, fun y hy hyn => ?_, hexp, hP⟩
  · obtain ⟨y, hy, hyn⟩ := Array.any_eq_true'.mp hex
    exact ⟨y, hy, by simpa using hyn⟩
  · have := Array.all_eq_true'.mp hall y hy
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hyn, not_true_eq_false, false_or,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨ha, hm⟩, hnr⟩, hp⟩ := this
    refine ⟨ha, hm, hnr, ?_⟩
    split at hp
    · rename_i p hbgp
      obtain ⟨⟨name, mech⟩, hmem, hp⟩ := List.any_eq_true.mp hp
      refine ⟨p, hbgp, name, mech, hmem, ?_⟩
      split at hp
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at hp
        · rename_i z hz
          exact ⟨z, hz, by simpa using hp⟩
        · cases hp
      · cases hp
    · cases hp

/-- The CB-root `orig`. -/
theorem orig_update (hc : Checks N P E) {o : Fin N.size} (ho : origin? N = some o)
    (Y : N.system.States) (hY : ∀ k, Inv P k (Y k)) :
    Q N o .orig (N.system.update o Y #[]) := by
  obtain ⟨st, hst, heq, _⟩ := hc.step o Y hY
  rw [heq]
  obtain ⟨⟨y, hy, hyn⟩, hall, _⟩ := hc.originFacts ho
  obtain ⟨ha, hm, hnr, _⟩ := hall y hy hyn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨y, hy, hyn, ?_⟩
  rw [hmain]
  exact mem_mainRib_of_zero (by simp only [Fin.getElem_fin] at hy; simp [hy]) hnr ha hm

/-- What a router's candidates are, when it passes `adminOk`: routing routes of positive
distance. -/
theorem candidates_admin {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (hadm : adminOk r = true) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands) :
    ∀ y ∈ cands, y.nonRouting = false → 1 ≤ y.admin := by
  simp only [adminOk, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at hadm
  obtain ⟨⟨⟨⟨hk, hann⟩, hagg⟩, hext⟩, hlinks⟩ := hadm
  exact bgpCandidates_admin h hk hann hagg hext hlinks

/-- The CB-root `reach` at the origin. -/
theorem reach_root (hc : Checks N P E) {o : Fin N.size} (ho : origin? N = some o)
    (Y : N.system.States) (hY : ∀ k, Inv P k (Y k)) (horig : Q N o .orig (Y o)) :
    Q N o .reach (N.system.update o Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step o Y hY
  rw [heq]
  obtain ⟨hidx, _, _, hadm, _⟩ := hc.router o
  obtain ⟨_, hall, hexp, hU⟩ := hc.originFacts ho
  obtain ⟨y, hy, hyn, hym⟩ := horig
  obtain ⟨_, _, _, p, hp, name, mech, hmem, pol, hpol, z, hz, hzn⟩ := hall y hy hyn
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : N.states Y N.routers[o].index = Y o := by rw [hidx, states_fin]
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_origin hcands hmem hpol (hold ▸ hym) hz
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ st.bgpBest, b.network = dst := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel, ← hzn, ← hcn]
    exact selectBgp_nonempty hc'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hb))
  have hadm' := candidates_admin hp hadm hcands b hbc
  refine ⟨b, hb, hbn, ?_, ?_⟩
  · rcases hU b (mem_P_of_best hinv hb hbn) hbn with h | ⟨hnr, ha⟩
    · exact Or.inr ⟨h, hexp⟩
    · have := hadm' hnr; omega
  · cases hnr : b.nonRouting
    · exact Or.inr (hadm' hnr)
    · exact Or.inl rfl

/-- What `destOk` says of a router. -/
theorem destFacts {r : Router} (h : destOk r = true) :
    r.base.all (outsideB block ·.network) = true ∧
    (∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false) := by
  simp only [destOk, Bool.and_eq_true] at h
  obtain ⟨hbase, hbgp⟩ := h
  refine ⟨hbase, ?_⟩
  split at hbgp
  · rename_i p hp
    exact ⟨p, hp, by simpa using hbgp⟩
  · cases hbgp

/-- The CB-edge `reach` over a link `u → v`. -/
theorem reach_edge (hc : Checks N P E) {u v : Fin N.size} (huv : EdgeOk N P u v)
    (Y : N.system.States) (hY : ∀ k, Inv P k (Y k)) (hsrc : Q N u .reach (Y u))
    (hconn : Q N v .conn (Y v)) : Q N v .reach (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step v Y hY
  rw [heq]
  obtain ⟨hidx, _, _, hadm, _⟩ := hc.router v
  have hbc := hc.block v
  obtain ⟨_, hdest, hroute, l, hl, hls, ⟨pu, hpu⟩, hap, hpass⟩ := huv
  obtain ⟨hbase, ⟨pv, hpv, hmp⟩⟩ := destFacts hdest
  obtain ⟨r, hr, hrn, hsend, hrt⟩ := hsrc
  obtain ⟨e, he, z, hz, hznh, _, hzn⟩ := hpass r (mem_P_of_best (hY u) hr hrn)
    hrn (by rcases hrt with h | h; exact Or.inl h; exact Or.inr (by omega))
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpv hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hls]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsu : N.states Y l.sender = Y u := by rw [hls]; exact states_fin Y u
  have hex := exports_mem' (hsu ▸ hxs) hpu hap hr hsend he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hidx, states_fin]
    unfold resolvedIn
    rw [hznh]
    simp [hconn l hl]
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz hres
  have hyn : y.network = dst := (congrArg Prod.fst hyz).trans hzn
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ st.bgpBest, b.network = dst := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel, ← hyn]
    exact selectBgp_nonempty hy
  -- The best path is active: BGP offers the main RIB its only route to the destination.
  have hS := states_inv hY
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst hbc hbase (hS _).1 (fun l _ => (hS _).1)
    (fun l _ => (hS _).1)
  simp only [hpv, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hbnr : b.nonRouting = false := hroute b (mem_P_of_best hinv hb hbn) hbn
  obtain ⟨y', hy', hy'n⟩ : ∃ y' ∈ st.main, y'.network = dst := by
    rw [hmain]
    exact mainRib_nonempty
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rw [hmain] at hy'
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (by simp [InBlock, block, hy'n]) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  have hact : (Rib.ofRoutes st.main).isActive y' = true := by
    rw [hmain] at hy' ⊢
    exact isActive_mainRib hy'
  have hy'c : y' ∈ cands := mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hy'b))
  refine ⟨y', hy'b, hy'n, Or.inl hact, ?_⟩
  cases hnr : y'.nonRouting
  · exact Or.inr (candidates_admin hpv hadm hcands y' hy'c hnr)
  · exact Or.inl rfl

end VCs

/-! ## The CB-graph -/

theorem mem_edges {e : Edge N.size Fact} (he : e ∈ edges N E) :
    ∃ uv ∈ E, ∃ (hu : uv.1 < N.size) (hv : uv.2 < N.size), e.src = ⟨uv.1, hu⟩ ∧
      e.dst = ⟨uv.2, hv⟩ ∧ e.prem = .reach ∧ e.own = [.conn] ∧ e.concl = .reach := by
  simp only [edges, List.mem_filterMap] at he
  obtain ⟨⟨u, v⟩, huv, he⟩ := he
  split at he
  · rename_i hu
    split at he
    · rename_i hv
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨(u, v), huv, hu, hv, rfl, rfl, rfl, rfl, rfl⟩
    · cases he
  · cases he

theorem Checks.edge (hc : Checks N P E) {e : Edge N.size Fact} (he : e ∈ edges N E) :
    EdgeOk N P e.src e.dst ∧ e.prem = .reach ∧ e.own = [.conn] ∧ e.concl = .reach := by
  obtain ⟨uv, huv, hu, hv, hs, hd, hp, ho, hcl⟩ := mem_edges he
  rw [hs, hd]
  exact ⟨hc.edgeOk uv huv hu hv, hp, ho, hcl⟩

/-- The CB-graph of the route to the destination. -/
def graph (hc : Checks N P E) : SystemCBGraph N.system (Quiet N) Fact {} where
  Inv := Inv P
  Q := Q N
  roots := roots N
  edges := edges N E
  edge_ne e he := (hc.edge he).1.1
  inv_empty v := inv_empty v.val
  inv_update v Y x hx hY := by
    subst hx
    obtain ⟨st, _, heq, hinv⟩ := hc.step v Y hY
    rw [heq]; exact hinv
  root_update r hr Y x hx hY hown := by
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact conn_update hc v Y hY
    · split at hr
      · rename_i o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact orig_update hc ho Y hY
        · exact reach_root hc ho Y hY (hown .orig (by simp))
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    subst hx
    obtain ⟨hok, hprem, hownl, hconcl⟩ := hc.edge he
    rw [hconcl]
    rw [hprem] at hsrc
    exact reach_edge hc hok Y hY hsrc (hown .conn (by simp [hownl]))

theorem init_inv : ∀ v, Inv P v (N.init v) := fun v => inv_empty v.val

/-! ## The property -/

variable (N) in
/-- Every router, with `reach`. -/
def allTargets : List (Fin N.size × Fact) :=
  (List.finRange N.size).map (·, .reach)

variable (N) in
/-- The edge routers, with `reach`. -/
def edgeTargets : List (Fin N.size × Fact) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, .reach)

variable (N) in
/-- The certificates: `k + 1` link-disjoint chains of the CB-graph to each target. -/
def certsOk (E : List (Nat × Nat)) (targets : List (Fin N.size × Fact)) (k : Nat) : Bool :=
  let R := roots N
  let Es := edges N E
  let S := Search.make R Es
  targets.all fun f => chainsOk R Es k f.1 f.2 (S.findChains (k + 1) f.1 f.2)

theorem selects_of_Q {i : Fin N.size} {x : RouterState} (h : Q N i .reach x) :
    ∃ r, Selects x r := by
  obtain ⟨b, hb, hbn, _⟩ := h
  exact ⟨b, hb, hbn⟩

/-- **R from the checks**: every router reaches the destination, if the checks pass and every
router ends a chain of the CB-graph. -/
theorem reach_of_checks (hc : Checks N P E) (hcert : certsOk N E (allTargets N) 0 = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  refine (graph hc).eventuallyStable init_inv (allTargets N) (fun f hf => ?_) _ ?_
  · have := connected_of_chainsOk (F := []) (List.all_eq_true.mp hcert f hf) [] (by simp)
      (by simp)
    rw [avoiding_nil, avoiding_nil] at this
    exact this
  · intro Y _ hQ i
    exact selects_of_Q (hQ (i, .reach) (by simp [allTargets]))

/-- **RF from the checks**: every edge router reaches the destination when any `k` links
fail, if the checks pass and every edge router ends `k + 1` link-disjoint chains. -/
theorem reach_despite_failures_of_checks (hc : Checks N P E) (k : Nat)
    (hcert : certsOk N E (edgeTargets N) k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  refine (graph hc).eventuallyStable_chains init_inv (edgeTargets N) k
    (fun f => (Search.make (roots N) (edges N E)).findChains (k + 1) f.1 f.2)
    (fun f hf => List.all_eq_true.mp hcert f hf) _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    exact selects_of_Q (hQ (i, .reach) (by
      simp only [edgeTargets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩))
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    have hne : i ≠ j := fun h => (hc.router i).2.2.2.2 l hl (by rw [hls, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.ReferenceC
