import experiments.tolerance.spec.Spec
import experiments.tolerance.spec.Properties.Reach
import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Links
import LeanBatfishLib.Smt.Selection
import experiments.tolerance.reference.Lemmas

/-!
# Fault tolerance from symbolic interfaces: the lower bound and the upper bound

Adapted from the reference proof of the fat-tree experiment
(`experiments/fattree/reference-c/Proof.lean`), which proves reachability; the part on the
upper bound is new. A network gives two predicates on routes for each router `i`, and a list
`E` of links:

* the **interface** `P i`: every route the router ever holds for the destination. The
  invariant is that every router keeps the destination in its interface (`KeepsBlockP`) and
  that every route is usable for forwarding;
* the **good routes** `G i`: the routes the router ends up selecting;
* the **CB-edges** `E`: the links along which good routes spread from the origin.

**The lower bound** (`tolerates_of_checks`) is by a CB-graph. Its predicates: `conn`, the
router resolves the addresses of its BGP neighbors; `orig`, the origin's main RIB has its
connected route to the destination; `reach`, the router selects a route to the destination
that it advertises, and the routes it selects for the destination are good. CB-roots: `conn`
at every router; `orig` at the origin; `reach` at the origin, given its `orig`. CB-edges:
`reach` over each link `u → v` of `E`, given `v`'s `conn`. If every edge router ends `k + 1`
chains of CB-edges that share no link, any `k` failed links leave it one chain, so the network
tolerates `k` failed links.

What the lower bound needs (`Checks`) splits in two. The facts that do not mention routes are
Boolean checks on the network (`netOk`, `originOk`, `destOk`). The facts about every route of
an interface are `Prop`s: the conditions of `step_blockP` for each router (`BlockRouterP`),
and for each CB-edge `u → v`, that every good route of `u` gets through the link to a good
route of `v` with `u`'s address as next hop (`LinkReach`), and that at `v` a good route beats
every other route of the interface (`Dominates`). A network proves them by symbolic
verification conditions, one per class of links.

**The upper bound** (`not_tolerates_of_cut`) is by a cut. A set `S` of routers is cut off by
failed links `F` if every link into `S` from a router outside it has failed or carries no
route of its sender's interface for the destination (`Blocked`, again a condition on every
route of an interface). Take the schedule under which the links of `F` are down from the
start (`downSchedule`): it is fair except on `F`, and under it no router of `S` ever holds a
route for the destination, by the same step lemma as the invariant, with the empty interface
for the routers of `S` and for what is read over a failed link (`cut_keeps`). So an edge
router in `S` never selects a route for the destination, and the network does not tolerate
the failure of `F`.
-/

namespace Tolerance.Reference

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Tolerance

/-- The block of the invariant: the destination. -/
def block (p : Prefix) : Bool := decide (p = dst)

/-- Peers outside the network may announce anything. -/
def menu : Nat → Ip → Route → Prop := fun _ _ _ => True

/-- Route `z` was received from the neighbor at `ip`. -/
def From (ip : Ip) (z : Route) : Prop := z.bgp.map (·.receivedFrom) = some (.ip ip)

theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = dst := by
  simpa [InBlock, block] using h

theorem inBlock_of_net {x : Route} (h : x.network = dst) : InBlock block x := by
  simp [InBlock, block, h]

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

/-- Two sessions of a router with the same neighbor address are with the same router. -/
def peersOk (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.bgpLinks.all fun l' =>
    l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender

/-- The checks on the network as a whole. -/
def netOk : Bool :=
  N.stepCheck &&
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => r.index == i && fwdRouterB r && connOk r && adminOk r && peersOk r &&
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
that is no connected route gets through to a route of `Gv`, with `u`'s address as next hop. -/
def LinkReach (u v : Router) (l : BgpLink) (Pu Gv : Route → Prop) : Prop :=
  ∀ b, Pu b → b.network = dst → (b.nonRouting = true ∨ b.admin ≠ 0) →
    ∃ e, Bgp.exportRoute u.config l.session.reverse b = .ok (some e) ∧
      ∃ z, Bgp.importRoute v.config l.session e = .ok (some z) ∧
        z.nextHop = .ip l.session.remoteIp ∧ z.protocol ≠ .aggregate ∧ z.network = dst ∧ Gv z

/-- The conditions of a CB-edge over the link `u → v`: the routes of `v`'s interface are
learned BGP routes, a good one beats any other, every good route of `u` gets through to a good
route of `v`, and whatever `v` receives of a good route of `u`, over any session with the same
neighbor address, is good. -/
def EdgeOk (P G : Nat → Route → Prop) (u v : Fin N.size) : Prop :=
  u ≠ v ∧ destOk N.routers[v] = true ∧
  (∀ b, P v b → b.network = dst → b.nonRouting = false ∧ b.isBgpRoute = true ∧
    (b.bgp.getD {}).isTrackableLocal = false) ∧
  Smt.Dominates (fun c => P v c ∧ c.network = dst) (G v) ∧
  ∃ l ∈ N.routers[v].bgpLinks, l.sender = u.val ∧ (∃ pu, N.routers[u].bgp = some pu) ∧
    l.session.reverse.additionalPaths = false ∧
    LinkReach N.routers[u] N.routers[v] l (fun b => P u b ∧ G u b) (G v) ∧
    ∀ l' ∈ N.routers[v].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
      ∀ k, N.routers[l'.sender]? = some k → ∀ x, P l'.sender x → G l'.sender x →
        InBlock block x →
        SendFitsP block (G v) k l'.session.reverse N.routers[v].config l'.session x

/-- What the proof relies on: the checks on the network and on the origin, whose routes are
all good; the conditions of `step_blockP` at every router; nothing a peer outside the network
announces for the destination is accepted; whatever a router receives fits its interface and
was received from the neighbor's address; and the conditions of the CB-edges `E`. -/
structure Checks (P G : Nat → Route → Prop) (E : List (Nat × Nat)) : Prop where
  net : netOk N = true
  origin : ∀ o, origin? N = some o → originOk N.routers[o] = true ∧
    ∀ b, P o b → b.network = dst →
      (b.bgp.map (·.receivedFrom) = some .self ∨ (b.nonRouting = false ∧ b.admin = 0)) ∧ G o b
  keeps : ∀ i : Fin N.size, BlockRouterP N block P menu N.routers[i]
  ext : ∀ i : Fin N.size, ∀ ip s, (ip, s) ∈ N.routers[i].externalPeers →
    ∀ x, InBlock block x → ∀ y, Bgp.importRoute N.routers[i].config s x ≠ .ok (some y)
  sendFrom : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    ∀ x, P l.sender x → InBlock block x →
      SendFitsP block (fun z => P i z ∧ From l.session.remoteIp z) k l.session.reverse
        N.routers[i].config l.session x
  edgeOk : ∀ uv ∈ E, ∀ (hu : uv.1 < N.size) (hv : uv.2 < N.size),
    EdgeOk N P G ⟨uv.1, hu⟩ ⟨uv.2, hv⟩

/-- What the proof needs of the routes peers outside the network announce: a next-hop address,
and that they may be used for forwarding. -/
structure Usable (Adm : Fin N.size → Input → Prop) : Prop where
  nextHop : ∀ i x, Adm i x → ∀ a ∈ x, a.2.nextHopIp?.isSome = true
  fwd : ∀ i x, Adm i x → ∀ a ∈ x, Fwd a.2

/-- A network that receives nothing. -/
theorem usable_quiet : Usable N (Quiet N) where
  nextHop i x hx a ha := by
    have hx : x = #[] := hx
    subst hx; simp at ha
  fwd i x hx a ha := by
    have hx : x = #[] := hx
    subst hx; simp at ha

variable {N} {P G : Nat → Route → Prop} {E : List (Nat × Nat)}
  {Adm : Fin N.size → Input → Prop}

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
on the routes of the interfaces, its base routes, redistribution, what each neighbor sends, and
that nothing a peer outside the network announces for the destination is accepted. -/
theorem blockRouterP_of {r : Router} {i : Nat} (hidx : r.index = i) (hb : blockOk r = true)
    (hext : ∀ ip s, (ip, s) ∈ r.externalPeers → ∀ x, InBlock block x →
      ∀ y, Bgp.importRoute r.config s x ≠ .ok (some y))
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
  · intro ip s hmem x _ hin y hy
    exact absurd hy (hext ip s hmem x hin y)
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

/-- What `netOk` says of each router. -/
theorem router_of_netOk (h : netOk N = true) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧ connOk N.routers[i] = true ∧
      adminOk N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) := by
  simp only [netOk, Bool.and_eq_true] at h
  obtain ⟨_, hall⟩ := h
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr i.isLt)
  rw [Array.getElem?_eq_getElem i.isLt] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq] at h1
  obtain ⟨⟨⟨⟨⟨hidx, hfwd⟩, hconn⟩, hadm⟩, _⟩, hself⟩ := h1
  exact ⟨hidx, hfwd, hconn, hadm, hself⟩

/-- What `netOk` says of the sessions of a router: the same neighbor address, the same
router. -/
theorem peers_of_netOk (h : netOk N = true) (i : Fin N.size) :
    ∀ l ∈ N.routers[i].bgpLinks, ∀ l' ∈ N.routers[i].bgpLinks,
      l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender := by
  simp only [netOk, Bool.and_eq_true] at h
  obtain ⟨_, hall⟩ := h
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr i.isLt)
  rw [Array.getElem?_eq_getElem i.isLt] at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨_, hpeers⟩, _⟩ := h1
  intro l hl l' hl' hip
  have := Array.all_eq_true'.mp (Array.all_eq_true'.mp hpeers l hl) l' hl'
  simpa [hip] using this

/-- The invariant: the router's routes for the destination are in its interface, and every
route is usable for forwarding. -/
def Inv (P : Nat → Route → Prop) (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlockP block (P i.val) x ∧ AllFwd x

/-- Route `b`, a best path of router `r` in state `x`, is one `r` advertises: it is active in
the main RIB, or it is `r`'s own and `r` advertises from its BGP RIB. -/
def Sendable (r : Router) (x : RouterState) (b : Route) : Prop :=
  (Rib.ofRoutes x.main).isActive b = true ∨
    (b.bgp.map (·.receivedFrom) = some .self ∧ r.config.exportBgpFromBgpRib = true)

variable (N G) in
/-- The predicates. -/
def Q (i : Fin N.size) : Fact → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[i].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ N.routers[i].base, y.network = dst ∧ y ∈ x.main
  | .reach, x => (∃ b ∈ x.bgpBest, b.network = dst ∧ Sendable N.routers[i] x b ∧
      (b.nonRouting = true ∨ 1 ≤ b.admin)) ∧
      (∀ y ∈ x.bgpBest, y.network = dst → G i y) ∧ (∀ y ∈ x.main, y.network = dst → G i y)

section Steps

theorem Checks.router (hc : Checks N P G E) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧ connOk N.routers[i] = true ∧
      adminOk N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) :=
  router_of_netOk hc.net i

theorem Checks.stepCheck (hc : Checks N P G E) : N.stepCheck = true := by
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
theorem Checks.step (hc : Checks N P G E) (hA : Usable N Adm) (i : Fin N.size)
    (Y : N.system.States) (input : Input) (hin : Adm i input) (hY : ∀ k, Inv P k (Y k)) :
    ∃ st, N.routers[i].step N.routers (N.states Y) input = .ok st ∧
      N.system.update i Y input = st ∧ Inv P i st := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc.stepCheck i Y input (hA.nextHop i input hin)
  refine ⟨st, hst, heq, ?_⟩
  obtain ⟨hidx, hfwd, _, _, _⟩ := hc.router i
  have hS := states_inv hY
  refine ⟨?_, step_fwd hst hfwd (fun k => (hS k).2) (hA.fwd i input hin)⟩
  have := step_blockP hst (hc.keeps i) (hS _).1 (fun _ _ _ => trivial) (fun l _ => (hS _).1)
    (fun l _ => (hS _).1) (fun l _ => (hS _).1)
  rwa [hidx] at this

/-- A best path of a router for the destination is in its interface. -/
theorem mem_P_of_best {i : Fin N.size} {x : RouterState} (hx : Inv P i x) {b : Route}
    (hb : b ∈ x.bgpBest) (hbn : b.network = dst) : P i.val b :=
  hx.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

/-- A route of a router's main RIB for the destination is in its interface. -/
theorem mem_P_of_main {i : Fin N.size} {x : RouterState} (hx : Inv P i x) {b : Route}
    (hb : b ∈ x.main) (hbn : b.network = dst) : P i.val b :=
  hx.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

end Steps

section VCs

/-- The CB-root `conn`. -/
theorem conn_update (hc : Checks N P G E) (hA : Usable N Adm) (i : Fin N.size)
    (Y : N.system.States) (input : Input) (hin : Adm i input) (hY : ∀ k, Inv P k (Y k)) :
    Q N G i .conn (N.system.update i Y input) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step hA i Y input hin hY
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
theorem Checks.originFacts (hc : Checks N P G E) {o : Fin N.size} (ho : origin? N = some o) :
    (∃ y ∈ N.routers[o].base, y.network = dst) ∧
    (∀ y ∈ N.routers[o].base, y.network = dst →
      y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false ∧
      ∃ p, N.routers[o].bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination N.routers[o].config p ∧
        ∃ pol, name.bind N.routers[o].config.routingPolicies.find? = some pol ∧
          ∃ z, Bgp.redistribute N.routers[o].config p pol mech y = .ok (some z) ∧ z.network = dst) ∧
    N.routers[o].config.exportBgpFromBgpRib = true ∧
    (∀ b, P o b → b.network = dst →
      (b.bgp.map (·.receivedFrom) = some .self ∨ (b.nonRouting = false ∧ b.admin = 0)) ∧
        G o b) := by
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
theorem orig_update (hc : Checks N P G E) (hA : Usable N Adm) {o : Fin N.size}
    (ho : origin? N = some o) (Y : N.system.States) (input : Input) (hin : Adm o input)
    (hY : ∀ k, Inv P k (Y k)) : Q N G o .orig (N.system.update o Y input) := by
  obtain ⟨st, hst, heq, _⟩ := hc.step hA o Y input hin hY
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
theorem reach_root (hc : Checks N P G E) (hA : Usable N Adm) {o : Fin N.size}
    (ho : origin? N = some o) (Y : N.system.States) (input : Input) (hin : Adm o input)
    (hY : ∀ k, Inv P k (Y k)) (horig : Q N G o .orig (Y o)) :
    Q N G o .reach (N.system.update o Y input) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step hA o Y input hin hY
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
  refine ⟨⟨b, hb, hbn, ?_, ?_⟩, fun y hy hyn => (hU y (mem_P_of_best hinv hy hyn) hyn).2,
    fun y hy hyn => (hU y (mem_P_of_main hinv hy hyn) hyn).2⟩
  · rcases (hU b (mem_P_of_best hinv hb hbn) hbn).1 with h | ⟨hnr, ha⟩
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
theorem reach_edge (hc : Checks N P G E) (hA : Usable N Adm) {u v : Fin N.size}
    (huv : EdgeOk N P G u v) (Y : N.system.States) (input : Input) (hin : Adm v input)
    (hY : ∀ k, Inv P k (Y k)) (hsrc : Q N G u .reach (Y u)) (hconn : Q N G v .conn (Y v)) :
    Q N G v .reach (N.system.update v Y input) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step hA v Y input hin hY
  rw [heq]
  obtain ⟨hidx, _, _, hadm, _⟩ := hc.router v
  have hbc := hc.keeps v
  obtain ⟨_, hdest, hroute, hdom, l, hl, hls, ⟨pu, hpu⟩, hap, hpass, hgood⟩ := huv
  obtain ⟨hbase, ⟨pv, hpv, hmp⟩⟩ := destFacts hdest
  obtain ⟨⟨r, hr, hrn, hsend, hrt⟩, hGbest, hGmain⟩ := hsrc
  have hPr : P u.val r := mem_P_of_best (hY u) hr hrn
  obtain ⟨e, he, z, hz, hznh, _, hzn, _⟩ := hpass r ⟨hPr, hGbest r hr hrn⟩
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
  -- The candidate was received from `u`'s address, as the import of what `u` sent.
  have hzfrom : From l.session.remoteIp z :=
    ((hc.sendFrom v l hl _ hk r (by rw [hls]; exact hPr) (inBlock_of_net hrn)).1 e he z hz
      (inBlock_of_net hzn)).2
  have hyfrom : From l.session.remoteIp y :=
    (show y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) from
      congrArg (fun k => k.2.1) hyz).trans hzfrom
  -- Every candidate is in the interface, and one received from `u`'s address is good: `u`'s
  -- main RIB and best paths are good, so what it sends is.
  have hS := states_inv hY
  have hT : Every (FitsP block fun c => P v.val c ∧ (From l.session.remoteIp c → G v.val c))
      cands := by
    refine bgpCandidates_fits (Pold := P v.val)
      (Pk := fun s x => P s x ∧ (s = l.sender → G s x)) (M := fun _ _ => True) hcands
      hbc.bgp.announcements (hbc.bgp.aggregates pv hpv) ?_ ?_ hbc.bgp.addPaths hbc.bgp.generated
      ?_ ?_ (fun _ _ _ => trivial) ?_ ?_
    · intro name mech _ pol _ x hx hxin y' hy'
      rw [LeanBatfish.Smt.redistribute_bgp (hroute x hx (net_of_inBlock hxin)).2.1] at hy'
      cases hy'
    · intro ip s hmem x _ hxin y' hy' _
      exact absurd hy' (hc.ext v ip s hmem x hxin y')
    · intro l' hl' k hk' x hx hxin
      have hfrom := hc.sendFrom v l' hl' k hk' x hx.1 hxin
      by_cases hip : l'.session.remoteIp = l.session.remoteIp
      · have hsnd : l'.sender = l.sender := peers_of_netOk hc.net v l' hl' l hl hip
        have hg := hgood l' hl' hip k hk' x hx.1 (hsnd ▸ hx.2 hsnd) hxin
        exact ⟨fun y' hy' z' hz' hzin => ⟨(hfrom.1 y' hy' z' hz' hzin).1,
            fun _ => hg.1 y' hy' z' hz' hzin⟩,
          fun hb y' hy' z' hz' hzin => ⟨(hfrom.2 hb y' hy' z' hz' hzin).1,
            fun _ => hg.2 hb y' hy' z' hz' hzin⟩⟩
      · refine hfrom.mono fun z' hz' => ⟨hz'.1, fun hf => ?_⟩
        exact absurd (by have h := hz'.2.symm.trans hf; simpa using h) hip
    · rw [hidx]
      exact (Every.ofKeepsP (hS v.val).1).1
    · intro l' hl' x hx hxin
      refine ⟨(Every.ofKeepsP (hS l'.sender).1).1 x hx hxin, fun hs => ?_⟩
      rw [hs, hsu] at hx
      rw [hs, hls]
      exact hGmain x hx (net_of_inBlock hxin)
    · intro l' hl' x hx hxin
      refine ⟨(Every.ofKeepsP (hS l'.sender).1).2.2.1 x hx hxin, fun hs => ?_⟩
      rw [hs, hsu] at hx
      rw [hs, hls]
      exact hGbest x hx (net_of_inBlock hxin)
  have hGy : G v.val y := (hT y hy (inBlock_of_net hyn)).2 hyfrom
  -- So the best paths are good.
  have hbestG : ∀ x ∈ st.bgpBest, x.network = dst → G v.val x := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel]
    exact LeanBatfish.Smt.selectBgp_dominant_of (C := fun c => P v.val c ∧ c.network = dst)
      (fun c hc' hcn => ⟨(hT c hc' (inBlock_of_net hcn)).1, hcn⟩)
      (fun c hc' => (hroute c hc'.1 hc'.2).2.2) ⟨y, hy, hyn, hGy⟩ hdom
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ st.bgpBest, b.network = dst := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel, ← hyn]
    exact selectBgp_nonempty hy
  -- The best path is active: BGP offers the main RIB its only routes to the destination.
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst hbc hbase (hS _).1 (fun l _ => (hS _).1)
    (fun l _ => (hS _).1)
  simp only [hpv, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hbnr : b.nonRouting = false := (hroute b (mem_P_of_best hinv hb hbn) hbn).1
  have hmainBest : ∀ w ∈ st.main, w.network = dst → w ∈ st.bgpBest := by
    intro w hw hwn
    rw [hmain] at hw
    rcases Array.mem_append.mp (mem_mainRib hw) with h | h
    · exact absurd (inBlock_of_net hwn) (hoth w h)
    · exact (Array.mem_filter.mp h).1
  obtain ⟨y', hy', hy'n⟩ : ∃ y' ∈ st.main, y'.network = dst := by
    rw [hmain]
    exact mainRib_nonempty
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := hmainBest y' hy' hy'n
  have hact : (Rib.ofRoutes st.main).isActive y' = true := by
    rw [hmain] at hy' ⊢
    exact isActive_mainRib hy'
  have hy'c : y' ∈ cands := mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hy'b))
  refine ⟨⟨y', hy'b, hy'n, Or.inl hact, ?_⟩, hbestG,
    fun w hw hwn => hbestG w (hmainBest w hw hwn) hwn⟩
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

theorem Checks.edge (hc : Checks N P G E) {e : Edge N.size Fact} (he : e ∈ edges N E) :
    EdgeOk N P G e.src e.dst ∧ e.prem = .reach ∧ e.own = [.conn] ∧ e.concl = .reach := by
  obtain ⟨uv, huv, hu, hv, hs, hd, hp, ho, hcl⟩ := mem_edges he
  rw [hs, hd]
  exact ⟨hc.edgeOk uv huv hu hv, hp, ho, hcl⟩

/-- The CB-graph of the route to the destination. -/
def graph (hc : Checks N P G E) (hA : Usable N Adm) : SystemCBGraph N.system Adm Fact {} where
  Inv := Inv P
  Q := Q N G
  roots := roots N
  edges := edges N E
  edge_ne e he := (hc.edge he).1.1
  inv_empty v := inv_empty v.val
  inv_update v Y x hx hY := by
    obtain ⟨st, _, heq, hinv⟩ := hc.step hA v Y x hx hY
    rw [heq]; exact hinv
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact conn_update hc hA v Y x hx hY
    · split at hr
      · rename_i o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact orig_update hc hA ho Y x hx hY
        · exact reach_root hc hA ho Y x hx hY (hown .orig (by simp))
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hok, hprem, hownl, hconcl⟩ := hc.edge he
    rw [hconcl]
    rw [hprem] at hsrc
    exact reach_edge hc hA hok Y x hx hY hsrc (hown .conn (by simp [hownl]))

theorem init_inv : ∀ v, Inv P v (N.init v) := fun v => inv_empty v.val

/-! ## The lower bound -/

variable (N) in
/-- The edge routers, with `reach`. -/
def edgeTargets : List (Fin N.size × Fact) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, .reach)

variable (N) in
/-- The certificates: more than `k` link-disjoint chains of the CB-graph to each target, as
`cert` gives them. -/
def certsOk (E : List (Nat × Nat)) (targets : List (Fin N.size × Fact)) (k : Nat)
    (cert : Fin N.size × Fact → List Chain) : Bool :=
  let R := roots N
  let Es := edges N E
  targets.all fun f => chainsOk R Es k f.1 f.2 (cert f)

theorem selects_of_Q {i : Fin N.size} {x : RouterState} (h : Q N G i .reach x) :
    ∃ r, Selects x r := by
  obtain ⟨⟨b, hb, hbn, _⟩, _⟩ := h
  exact ⟨b, hb, hbn⟩

theorem mem_edgeTargets {i : Fin N.size} (hi : IsEdge N i) : (i, Fact.reach) ∈ edgeTargets N := by
  simp only [edgeTargets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨i, by simpa [IsEdge] using hi, rfl⟩

/-- **The lower bound**: the network tolerates `k` failed links, if the checks pass and every
edge router ends more than `k` link-disjoint chains of the CB-graph. -/
theorem tolerates_of_checks (hc : Checks N P G E) (k : Nat)
    (cert : Fin N.size × Fact → List Chain)
    (hcert : certsOk N E (edgeTargets N) k cert = true) :
    Tolerates N (Reach.Requirement N) k := by
  intro F hF hk
  refine (graph hc (usable_quiet N)).eventuallyStable_chains init_inv (edgeTargets N) k cert
    (fun f hf => List.all_eq_true.mp hcert f hf) _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    exact selects_of_Q (hQ (i, .reach) (mem_edgeTargets hi))
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    have hne : i ≠ j := fun h => (hc.router i).2.2.2.2 l hl (by rw [hls, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

/-! ## The upper bound -/

/-- The schedule under which the links `F` are down from the start: every router updates at
every time on the states of the time before, except that over a link of `F` it reads the
initial state forever. -/
def downSchedule (n : Nat) (F : List (Fin n × Fin n)) : Schedule n where
  active := fun _ _ => true
  dataTime := fun t i k => if (k, i) ∈ F then 0 else t - 1
  causal := fun t i k => by
    show (if (k, i) ∈ F then 0 else t + 1 - 1) ≤ t
    split <;> omega

/-- It is fair except on `F`. -/
theorem downSchedule_fairExcept (n : Nat) (F : List (Fin n × Fin n)) :
    (downSchedule n F).FairExcept F := by
  refine ⟨fun i t => ⟨t + 1, Nat.lt_succ_self t, rfl⟩, fun u v huv t => ⟨t + 1, fun s hs => ?_⟩⟩
  show t ≤ (if (u, v) ∈ F then 0 else s - 1)
  rw [if_neg huv]
  omega

variable (N) in
/-- No route of the sender's interface for the destination gets through session `l` of router
`v`. -/
def Blocked (P : Nat → Route → Prop) (v : Fin N.size) (l : BgpLink) : Prop :=
  ∀ k, N.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock block x →
    SendFitsP block (fun _ => False) k l.session.reverse N.routers[v].config l.session x

variable (N) in
/-- The routers `S` are cut off by the failed links `F`: a router of `S` has no route for the
destination of its own, and each of its sessions is with a router of `S`, over a link of `F`,
or lets no route for the destination through. -/
structure Cut (P : Nat → Route → Prop) (S : Nat → Bool) (F : List (Fin N.size × Fin N.size)) :
    Prop where
  dest : ∀ v : Fin N.size, S v.val = true →
    destOk N.routers[v] = true ∧ blockOk N.routers[v] = true
  links : ∀ v : Fin N.size, S v.val = true → ∀ l ∈ N.routers[v].bgpLinks,
    S l.sender = true ∨ (∃ h : l.sender < N.size, (⟨l.sender, h⟩, v) ∈ F) ∨ Blocked N P v l

variable (N) in
/-- The interfaces as router `v` sees them when `S` is cut off by `F`: empty for the routers
of `S` and for those it reads over a link of `F`. -/
def cutP (P : Nat → Route → Prop) (S : Nat → Bool) (F : List (Fin N.size × Fin N.size))
    (v : Fin N.size) (k : Nat) : Route → Prop :=
  if S k = true ∨ (∃ h : k < N.size, (⟨k, h⟩, v) ∈ F) then fun _ => False else P k

theorem cutP_pos {S : Nat → Bool} {F : List (Fin N.size × Fin N.size)} {v : Fin N.size} {k : Nat}
    (h : S k = true ∨ (∃ h : k < N.size, (⟨k, h⟩, v) ∈ F)) :
    cutP N P S F v k = fun _ => False := if_pos h

theorem cutP_imp {S : Nat → Bool} {F : List (Fin N.size × Fin N.size)} {v : Fin N.size} {k : Nat}
    {x : Route} (h : cutP N P S F v k x) : P k x := by
  unfold cutP at h
  split at h
  · exact h.elim
  · exact h

/-- One update of a router that `F` cuts off, on states that keep the block in the interfaces
it sees: it holds no route for the destination. -/
theorem cut_step (hc : Checks N P G E) {S : Nat → Bool} {F : List (Fin N.size × Fin N.size)}
    (hcut : Cut N P S F) {v : Fin N.size} (hS : S v.val = true) (Y : N.system.States)
    (input : Input) (hin : Quiet N v input) (hY : ∀ k, Inv P k (Y k))
    (hYc : ∀ k : Fin N.size, KeepsBlockP block (cutP N P S F v k.val) (Y k)) :
    KeepsBlockP block (fun _ => False) (N.system.update v Y input) := by
  obtain ⟨st, hst, heq, _⟩ := hc.step (usable_quiet N) v Y input hin hY
  rw [heq]
  obtain ⟨hidx, _⟩ := hc.router v
  have hkeep : ∀ k : Nat, KeepsBlockP block (cutP N P S F v k) (N.states Y k) := by
    intro k
    by_cases hk : k < N.size
    · rw [show N.states Y k = Y ⟨k, hk⟩ from dite_eq_left_of_eq_true (eq_true hk)]
      exact hYc ⟨k, hk⟩
    · rw [show N.states Y k = {} from dite_eq_right_of_eq_false (eq_false hk)]
      exact (inv_empty (P := cutP N P S F v) k).1
  -- The conditions of the step lemma at `v`, whose interface is empty.
  have hbr : BlockRouterP N block (cutP N P S F v) menu N.routers[v] := by
    obtain ⟨hdest, hblock⟩ := hcut.dest v hS
    refine blockRouterP_of hidx hblock (hc.ext v) ?_ ?_ ?_
    · exact base_outside (destFacts hdest).1
    · intro p _ name mech _ pol _ x hx
      rw [cutP_pos (Or.inl hS)] at hx
      exact hx.elim
    · intro l hl k hk x hx hin
      rw [cutP_pos (Or.inl hS)]
      rcases hcut.links v hS l hl with h | h | h
      · rw [cutP_pos (Or.inl h)] at hx
        exact hx.elim
      · rw [cutP_pos (Or.inr h)] at hx
        exact hx.elim
      · exact h k hk x (cutP_imp hx) hin
  have := step_blockP hst hbr (hkeep _) (fun _ _ _ => trivial) (fun l _ => hkeep _)
    (fun l _ => hkeep _) (fun l _ => hkeep _)
  rw [hidx, cutP_pos (Or.inl hS)] at this
  exact this

/-- Under the schedule with the links `F` down from the start, a router that `F` cuts off
never holds a route for the destination. -/
theorem cut_keeps (hc : Checks N P G E) {S : Nat → Bool} {F : List (Fin N.size × Fin N.size)}
    (hcut : Cut N P S F) (X : N.system.States) (hX : ∀ v, X v = {}) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t (v : Fin N.size), S v.val = true →
      KeepsBlockP block (fun _ => False) (N.system.run (downSchedule N.size F) env X t v) := by
  have hinv : ∀ t i, Inv P i (N.system.run (downSchedule N.size F) env X t i) :=
    N.system.run_invariant_adm (Quiet N) (Inv P) X
      (fun v => by rw [hX v]; exact inv_empty v.val)
      (fun i Y x hx hY => by
        obtain ⟨st, _, heq, h⟩ := hc.step (usable_quiet N) i Y x hx hY
        rw [heq]; exact h)
      _ env henv
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    match t with
    | 0 =>
      intro v _
      rw [System.run, hX v]
      exact (inv_empty (P := fun _ _ => False) v.val).1
    | t + 1 =>
      intro v hS
      rw [System.run]
      dsimp only
      split
      · refine cut_step hc hcut hS _ _ (henv _ _) (fun k => hinv _ k) fun k => ?_
        by_cases hf : (k, v) ∈ F
        · have ht : (downSchedule N.size F).dataTime (t + 1) v k = 0 := if_pos hf
          rw [ht, System.run, hX]
          exact (inv_empty (P := cutP N P S F v) k.val).1
        · have ht : (downSchedule N.size F).dataTime (t + 1) v k = t := if_neg hf
          rw [ht]
          by_cases hSk : S k.val = true
          · rw [cutP_pos (Or.inl hSk)]
            exact ih t (Nat.lt_succ_self t) k hSk
          · have hneg : ¬ (S k.val = true ∨
                ∃ h : k.val < N.size, ((⟨k.val, h⟩ : Fin N.size), v) ∈ F) :=
              fun h => h.elim hSk fun ⟨_, hm⟩ => hf hm
            rw [show cutP N P S F v k.val = P k.val from if_neg hneg]
            exact (hinv t k).1
      · rename_i hact
        exact absurd rfl hact

/-- A requirement that asks a route for the destination of a router that `F` cuts off is not
eventually stable when the links `F` fail. -/
theorem not_stable_of_cut (hc : Checks N P G E) {S : Nat → Bool}
    {F : List (Fin N.size × Fin N.size)} (hcut : Cut N P S F) {s : Fin N.size}
    (hs : S s.val = true) (φ : N.system.States → Prop)
    (hφ : ∀ Y : N.system.States, φ Y → ∃ r, Selects (Y s) r) :
    ¬ N.system.EventuallyStableExcept F (Quiet N) N.init φ := by
  intro h
  obtain ⟨T, hT⟩ := h (downSchedule N.size F) (downSchedule_fairExcept _ F) (fun _ _ => #[])
    (fun _ _ => rfl)
  obtain ⟨r, hr, hrn⟩ := hφ _ (hT T (Nat.le_refl T))
  exact (cut_keeps hc hcut N.init (fun _ => rfl) _ (fun _ _ => rfl) T s hs).1 r (by simp [hr])
    (by simp [InBlock, block, hrn])

/-- **The upper bound**: the network does not tolerate the failure of the links `F₀`, if the
checks pass and the links cut off an edge router. -/
theorem not_tolerates_of_cut (hc : Checks N P G E) {S : Nat → Bool}
    {F₀ : List (Fin N.size × Fin N.size)} (hF : ∀ l ∈ F₀, Link N l.1 l.2)
    (hcut : Cut N P S (bothWays N F₀)) {s : Fin N.size} (hs : S s.val = true)
    (hedge : IsEdge N s) : ¬ Tolerates N (Reach.Requirement N) F₀.length := fun h =>
  not_stable_of_cut hc hcut hs _ (fun _ hY => hY s hedge) (h F₀ hF (Nat.le_refl _))

end Tolerance.Reference
