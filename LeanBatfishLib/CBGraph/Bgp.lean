import LeanBatfishLib.CBGraph.Blocks
import LeanBatfishLib.CBGraph.Transfer
import LeanBatfishLib.CBGraph.System
import LeanBatfishLib.Lemmas.Model.StepOk
import LeanBatfishLib.Lemmas.Forwarding.Resolution

/-!
# Reaching an external prefix in a BGP network, from conditions on its links

For a network that runs BGP over direct links, with next hops resolved by connected routes
(`Network.plainBgp`, checked by `native_decide`), this file does once what every proof about a
prefix announced from outside needs: that updates succeed and keep the routers' interfaces,
that connected routes resolve the next hops, that a router with a candidate for the prefix
selects a route for it, active in its main RIB, and that a selected route is sent on.

What is left to the user is in the structure `PrefixProof`, about single routes and links only:

* an *interface* `P i` for each router `i`: a predicate on the routes it may hold for the prefix;
* `link_fits`: what a link makes (`Smt.transfer`: export, then import) of a route in the sender's
  interface is in the receiver's;
* `input_fits`: so is what a router imports from outside;
* `root`: the routers that import an announcement of the prefix at every update;
* `edge`: the links that deliver every route in the sender's interface.

The CB-graph is then `PrefixProof.graph`: its converged predicates are "the next hops resolve" and
"selects a route for the prefix, active in the main RIB". The conclusions, all from the CB-graph
theorems, are:

* `PrefixProof.eventuallyStable`: every router that the roots reach by edges (`Network.reaches`,
  computed) ends up selecting a route for the prefix, and every route that any router selects for
  it is in the router's interface;
* `PrefixProof.eventuallyStableExcept`: the same when links fail and roots are lost, for the
  routers that more than so many disjoint paths reach (`Network.pathsOk`, computed).

Nothing here depends on how the conditions on routes are proved: by the solver, by computation
or by hand.
-/

namespace LeanBatfish.Model

open LeanBatfish LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Reasoning

/-! ## The networks -/

/-- The addresses router `r` hears its BGP neighbors from: its links' and its external peers'. -/
def Router.neighborIps (r : Router) : List Ip :=
  r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)

/-- A connected route of `r`'s own covers `ip`, and is preferred to every route of a protocol. -/
def Router.connects (r : Router) (ip : Ip) : Bool :=
  r.base.any fun y => y.nonRouting == false && y.nonForwarding == false && y.admin == 0 &&
    y.metric == 0 && y.network == Prefix.make ip y.network.len

/-- Router `i` of `N` runs BGP and nothing else: no IGP, no static, aggregate or generated
routes, no multipath, no additional paths; and its connected routes cover its BGP neighbors. -/
def Network.plainRouter (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.announcements.isEmpty && r.bgp.isSome &&
  r.bgp.all (fun p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) &&
  r.neighborIps.all r.connects

/-- `N` is a network of routers that run BGP over direct links (`plainRouter`) and whose updates
never fail (`stepCheck`). A closed check, for `native_decide`. -/
def Network.plainBgp (N : Network) : Bool :=
  N.stepCheck && (List.finRange N.routers.size).all fun i => N.plainRouter i.val N.routers[i]

/-- What `plainRouter` says. -/
structure Network.PlainRouter (N : Network) (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  statics : N.routers[i].conditionalStatics = #[]
  generated : N.routers[i].vrf.generatedRoutes = #[]
  ospfLocal : N.routers[i].ospfLocal = #[]
  isisLocal1 : N.routers[i].isisLocal1 = #[]
  isisLocal2 : N.routers[i].isisLocal2 = #[]
  ospf : N.routers[i].ospf = none
  isis : N.routers[i].isis = none
  announcements : N.routers[i].announcements = #[]
  bgp : ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ N.routers[i].bgpLinks, l.sender < N.size ∧ l.sender ≠ i.val ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[]
  connects : ∀ ip ∈ N.routers[i].neighborIps, N.routers[i].connects ip = true

theorem Network.stepCheck_of_plainBgp {N : Network} (h : N.plainBgp = true) : N.stepCheck = true := by
  simp only [Network.plainBgp, Bool.and_eq_true] at h
  exact h.1

theorem Network.plainRouter_of {N : Network} (h : N.plainBgp = true) (i : Fin N.size) :
    N.PlainRouter i := by
  simp only [Network.plainBgp, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.2 i (List.mem_finRange i)
  simp only [Network.plainRouter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.all_eq_true', List.all_eq_true,
    Option.isSome_iff_exists, Option.all_eq_true_iff_get, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hst⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hann⟩, ⟨p, hp⟩⟩, hagg⟩,
    hlinks⟩, hconn⟩ := h
  refine ⟨hidx, hst, hgen, hol, hi1, hi2, hospf, hisis, hann, ⟨p, hp, ?_⟩, ?_, hconn⟩
  · have := hagg ⟨p, hp⟩
    simp only [hp, Option.get_some] at this
    exact this
  · intro l hl
    have := hlinks l hl
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- The routers' own routes lie in the given blocks. A closed check. -/
def Network.baseIn (N : Network) (blocks : List Prefix) : Bool :=
  N.routers.all fun r => r.base.all fun y => blocks.any (·.containsPrefix y.network)

/-- A prefix outside the blocks of the routers' own routes is not one of theirs. -/
theorem Network.base_ne {N : Network} {blocks : List Prefix} (h : N.baseIn blocks = true) {p : Prefix}
    (hp : ∀ q ∈ blocks, q.containsPrefix p = false) (i : Fin N.size) :
    ∀ y ∈ N.routers[i].base, y.network ≠ p := by
  intro y hy hyp
  simp only [Network.baseIn, Array.all_eq_true', List.any_eq_true] at h
  obtain ⟨q, hq, hc⟩ := h N.routers[i] (Array.getElem_mem _) y hy
  rw [hyp, hp q hq] at hc
  cases hc

/-! ## The conditions -/

/-- **What a proof about the prefix `p` in the network `N` consists of**, when the routers receive
from outside what `Adm` admits. Every condition is about one route, one import or one link. -/
structure PrefixProof (N : Network) (Adm : Fin N.size → Input → Prop) (p : Prefix) where
  /-- The network runs BGP over direct links (by `native_decide`). -/
  plain : N.plainBgp = true
  /-- No router originates the prefix (`Network.base_ne`). -/
  base : ∀ i : Fin N.size, ∀ y ∈ N.routers[i].base, y.network ≠ p
  /-- The routes router `i` may hold for the prefix. -/
  P : Nat → Route → Prop
  /-- They are BGP routes that route. -/
  bgp : ∀ i r, P i r → r.isBgpRoute = true ∧ r.nonRouting = false
  /-- What is announced from outside has a next hop. -/
  input_nextHop : ∀ i x, Adm i x → ∀ a ∈ x, a.2.nextHopIp?.isSome = true
  /-- What a router imports of an announcement of the prefix from outside is in its interface. -/
  input_fits : ∀ i x, Adm i x → ∀ a ∈ x, a.2.network = p → ∀ s, (a.1, s) ∈ N.routers[i].externalPeers →
    ∀ z, Bgp.importRoute N.routers[i].config s a.2 = .ok (some z) → P i z
  /-- What a link makes of a route in the sender's interface is in the receiver's. -/
  link_fits : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∀ h : l.sender < N.size,
    ∀ r, P l.sender r → r.network = p →
    ∀ z, Smt.transfer N.routers[l.sender].config N.routers[i].config l.session r = .ok (some z) → P i z
  /-- The routers that import an announcement of the prefix at every update. -/
  root : Fin N.size → Bool
  root_ok : ∀ i, root i = true → ∀ x, Adm i x → ∃ a ∈ x, a.2.network = p ∧
    (∃ e ∈ N.routers[i].externalPeers, e.1 = a.1) ∧
    ∀ e ∈ N.routers[i].externalPeers, e.1 = a.1 →
      ∃ z, Bgp.importRoute N.routers[i].config e.2 a.2 = .ok (some z) ∧ z.nextHop = .ip e.1
  /-- The links into a router that deliver every route in the sender's interface. -/
  edge : Fin N.size → BgpLink → Bool
  edge_ok : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, edge i l = true → ∀ h : l.sender < N.size,
    ∀ r, P l.sender r → r.network = p →
    ∃ z, Smt.transfer N.routers[l.sender].config N.routers[i].config l.session r = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp

namespace PrefixProof

variable {N : Network} {Adm : Fin N.size → Input → Prop} {p : Prefix} (G : PrefixProof N Adm p)

/-- The block of prefixes: `p` alone. -/
def only (p : Prefix) : Prefix → Bool := fun q => q == p

theorem inBlock_only {p : Prefix} {r : Route} : InBlock (only p) r ↔ r.network = p := by
  simp [InBlock, only]

/-- What the CB-graph says of a router: its BGP neighbors' addresses resolve (`conn`); it selects a
route for the prefix, active in its main RIB (`route`). -/
inductive Idx where
  | conn
  | route
  deriving DecidableEq, Repr, Hashable

/-- The converged predicates. -/
def Q (N : Network) (p : Prefix) : Fin N.size → Idx → RouterState → Prop
  | v, .conn, X => ∀ ip ∈ N.routers[v].neighborIps, Bgp.resolvable (Rib.ofRoutes X.main) ip = true
  | _, .route, X => ∃ m ∈ X.bgpBest, m.network = p ∧ (Rib.ofRoutes X.main).isActive m = true

/-- What a router may receive from outside. -/
def Menu (Adm : Fin N.size → Input → Prop) (p : Prefix) (k : Nat) (ip : Ip) (r : Route) : Prop :=
  ∃ h : k < N.size, ∃ x, Adm ⟨k, h⟩ x ∧ (ip, r) ∈ x ∧ r.network = p

theorem all_of_empty {α : Type} {rs : Array α} {f : α → Bool} (h : rs = #[]) : rs.all f = true := by
  rw [h]; simp

theorem redistribute_none {c : Configuration} {q : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r : Route} (hr : r.isBgpRoute = true) :
    Bgp.redistribute c q pol mech r = .ok none := by
  simp [Bgp.redistribute, hr, pure, Except.pure]

theorem transfer_eq {cu cv : Configuration} {s : Bgp.Session} {r e z : Route}
    (he : Bgp.exportRoute cu s.reverse r = .ok (some e)) (hz : Bgp.importRoute cv s e = .ok (some z)) :
    Smt.transfer cu cv s r = .ok (some z) := by
  simp only [Smt.transfer, he, bind, Except.bind]
  exact hz

theorem of_transfer {cu cv : Configuration} {s : Bgp.Session} {r z : Route}
    (h : Smt.transfer cu cv s r = .ok (some z)) :
    ∃ e, Bgp.exportRoute cu s.reverse r = .ok (some e) ∧ Bgp.importRoute cv s e = .ok (some z) := by
  simp only [Smt.transfer, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i o ho
    cases o with
    | none => cases h
    | some e => exact ⟨e, ho, h⟩

include G in
/-- The conditions of `step_blockP` on every router. -/
theorem blockRouter (i : Fin N.size) :
    BlockRouterP N (only p) G.P (Menu Adm p) N.routers[i] := by
  have f := Network.plainRouter_of G.plain i
  have hidx := f.index
  refine ⟨?_, all_of_empty f.statics, all_of_empty f.generated, all_of_empty f.ospfLocal,
    all_of_empty f.isisLocal1, all_of_empty f.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy
    exact fitsP_of_outside fun h => G.base i y hy (inBlock_only.mp h)
  · unfold OspfOwnP; rw [f.ospf]; trivial
  · unfold IsisOwnP; rw [f.isis]; trivial
  refine ⟨all_of_empty f.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q', hq', hagg, _⟩ := f.bgp
    rw [hq'] at hq; cases hq; rw [hagg]; simp
  · intro q _ name mech _ pol _ x hx _ y hy
    rw [redistribute_none (G.bgp _ _ hx).1] at hy; cases hy
  · intro ip s he x hx _ y hy _
    rw [hidx] at hx ⊢
    obtain ⟨_, inp, hadm, hmem, hnet⟩ := hx
    exact G.input_fits i inp hadm _ hmem hnet s he y hy
  · intro l hl k _
    exact (f.links l hl).2.2.1
  · intro l hl k _
    rw [(f.links l hl).2.2.2]; simp
  · intro l hl k hk x hx hin
    have hj := (f.links l hl).1
    have : k = N.routers[(⟨l.sender, hj⟩ : Fin N.size)] := by
      rw [Array.getElem?_eq_getElem hj] at hk; exact (Option.some.inj hk).symm
    subst this
    rw [hidx]
    refine ⟨fun y hy z hz _ => ?_, fun hb => ?_⟩
    · exact G.link_fits i l hl hj x hx (inBlock_only.mp hin) z (transfer_eq hy hz)
    · rw [(G.bgp _ _ hx).1] at hb; cases hb

/-! ## One update -/

theorem states_at (Y : N.system.States) {j : Nat} (h : j < N.size) : N.states Y j = Y ⟨j, h⟩ := by
  unfold Network.states
  simp only [h, ↓reduceDIte]
  rfl

theorem keeps_states {Y : N.system.States}
    (hY : ∀ w : Fin N.size, KeepsBlockP (only p) (G.P w.val) (Y w)) :
    ∀ k, KeepsBlockP (only p) (G.P k) (N.states Y k) := by
  intro k
  unfold Network.states
  by_cases h : k < N.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact keepsBlockP_empty

include G in
theorem menu_of {v : Fin N.size} {x : Input} (hx : Adm v x) :
    ∀ a ∈ x, InBlock (only p) a.2 → Menu Adm p N.routers[v].index a.1 a.2 := by
  intro a ha hin
  rw [(Network.plainRouter_of G.plain v).index]
  exact ⟨v.isLt, x, hx, ha, inBlock_only.mp hin⟩

/-- An update keeps the interfaces. -/
theorem step_keeps {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st)
    (hX : ∀ k, KeepsBlockP (only p) (G.P k) (X k)) (hx : Adm v x) :
    KeepsBlockP (only p) (G.P v.val) st := by
  have := step_blockP h (G.blockRouter v) (hX _) (G.menu_of hx)
    (fun l _ => hX _) (fun l _ => hX _) (fun l _ => hX _)
  rwa [(Network.plainRouter_of G.plain v).index] at this

theorem mem_of_mainRib {rs : Array Route} {m : Route} (h : m ∈ mainRib rs) : m ∈ rs := by
  unfold mainRib LeanBatfish.bestBy at h
  have h1 := mem_dedup h
  exact (Array.mem_filter.mp (Array.mem_filter.mp h1).1).1

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

/-- **After an update with a candidate for the prefix**, the router selects a route for it, active in
its main RIB. -/
theorem selects_after {v : Fin N.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (h : N.routers[v].step N.routers X x = .ok st)
    (hX : ∀ k, KeepsBlockP (only p) (G.P k) (X k)) (hx : Adm v x)
    (hcand : ∀ bp cands, N.routers[v].bgp = some bp →
      N.routers[v].bgpCandidates N.routers bp X (X N.routers[v].index)
        (Rib.ofRoutes (X N.routers[v].index).main) x = .ok cands → ∃ y ∈ cands, y.network = p) :
    Q N p v .route st := by
  have hst := G.step_keeps h hX hx
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨bp, hbp, _, hmp⟩ := (Network.plainRouter_of G.plain v).bgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyn⟩ := hcand bp cands hbp hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd heq; simp only at this; rw [this]; exact hb
  have hbin : InBlock (only p) b := inBlock_only.mpr (by rw [hbn, hyn])
  have hbnr : b.nonRouting = false := (G.bgp _ _ ((Every.ofKeepsP hst).2.2.1 b hb' hbin)).2
  have hbase : N.routers[v].base.all (outsideB (only p) ·.network) = true := by
    rw [Array.all_eq_true']
    intro y hy
    have := G.base v y hy
    simpa [outsideB, only] using this
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP h (G.blockRouter v) hbase (hX _)
    (fun l _ => hX _) (fun l _ => hX _)
  rw [hbp] at hmain
  simp only [exposed_single hmp] at hmain
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (p := p) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩),
      by rw [hbn, hyn], hbnr⟩
  rcases Array.mem_append.mp (mem_of_mainRib hm) with ho | hf
  · exact absurd (inBlock_only.mpr hmn) (hothers m ho)
  · refine ⟨m, (Array.mem_filter.mp hf).1, hmn, ?_⟩
    rw [hmain]
    exact isActive_mainRib hm

theorem mem_mainRib_zero {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (ha : y.admin = 0) (hm : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩
  simp [Array.all_eq_true', Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- After any update, the main RIB resolves what the router's connected routes cover. -/
theorem connects_after {r : Router} {net : Array Router} {X : Nat → RouterState} {x : Input}
    {st : RouterState} (h : r.step net X x = .ok st) {ip : Ip} (hc : r.connects ip = true) :
    Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  simp only [Router.connects, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨y, hy, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩⟩ := hc
  rw [hmain]
  refine resolvable_mainRib (r := y) (mem_mainRib_zero ?_ hnr ha hm) hnf y.network.len.isLt ?_
  · simp [hy]
  · exact hnet

theorem resolved_of {m : Rib} {z : Route} {ip : Ip} (hz : z.nextHop = .ip ip)
    (hr : Bgp.resolvable m ip = true) : resolvedIn m z = true := by
  unfold resolvedIn; rw [hz]; simp [hr]

/-- A router that imports an announcement of the prefix selects a route for it. -/
theorem root_update {c : Fin N.size} (hc : G.root c = true) (Y : N.system.States) (x : Input)
    (hx : Adm c x) (hY : ∀ w : Fin N.size, KeepsBlockP (only p) (G.P w.val) (Y w))
    (hconn : Q N p c .conn (Y c)) : Q N p c .route (N.system.update c Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok N (Network.stepCheck_of_plainBgp G.plain) c Y x
    (G.input_nextHop c x hx)
  rw [hup]
  obtain ⟨a, ha, hanet, ⟨e, he, hea⟩, himp⟩ := G.root_ok c hc x hx
  refine G.selects_after hst (G.keeps_states hY) hx ?_
  intro bp cands _ hcands
  have hsome : (N.routers[c].externalPeers.find? (·.1 == a.1)).isSome := by
    rw [Array.find?_isSome]; exact ⟨e, he, by simp [hea]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have he'm := Array.mem_of_find?_eq_some he'
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
  obtain ⟨z, hz, hznh⟩ := himp e' he'm he'1
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[c].index).main) z = true := by
    rw [(Network.plainRouter_of G.plain c).index, states_at Y c.isLt]
    exact resolved_of hznh (hconn _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e', Array.mem_toList_iff.mpr he'm, rfl⟩)))
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e' he' z hz hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := congrArg Prod.fst hyk
  rw [h1, (Reasoning.importRoute_network hz).1, hanet]

/-- Once the sender of a delivering link selects a route for the prefix, so does the receiver. -/
theorem edge_update {d : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[d].bgpLinks)
    (hj : l.sender < N.size) (hok : G.edge d l = true) (Y : N.system.States) (x : Input)
    (hx : Adm d x) (hY : ∀ w : Fin N.size, KeepsBlockP (only p) (G.P w.val) (Y w))
    (hsrc : Q N p ⟨l.sender, hj⟩ .route (Y ⟨l.sender, hj⟩)) (hown : Q N p d .conn (Y d)) :
    Q N p d .route (N.system.update d Y x) := by
  have f := Network.plainRouter_of G.plain d
  obtain ⟨st, hst, hup⟩ := update_ok N (Network.stepCheck_of_plainBgp G.plain) d Y x
    (G.input_nextHop d x hx)
  rw [hup]
  obtain ⟨b, hb, hbn, hact⟩ := hsrc
  have hPb : G.P l.sender b := (Every.ofKeepsP (hY ⟨l.sender, hj⟩)).2.2.1 b hb (inBlock_only.mpr hbn)
  obtain ⟨z, hxz, hznh⟩ := G.edge_ok d l hl hok hj b hPb hbn
  obtain ⟨e, hexp, himp⟩ := of_transfer hxz
  refine G.selects_after hst (G.keeps_states hY) hx ?_
  intro bp cands _ hcands
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hj
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨bpk, hbpk, _, _⟩ := (Network.plainRouter_of G.plain ⟨l.sender, hj⟩).bgp
  have hexs : e ∈ xs := by
    refine exports_mem (r := b) hxs hbpk (f.links l hl).2.2.1 ?_ ?_ hexp
    · rw [states_at Y hj]; exact hb
    · rw [states_at Y hj]; exact hact
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[d].index).main) z = true := by
    rw [f.index, states_at Y d.isLt]
    exact resolved_of hznh (hown _ (List.mem_append_left _
      (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩)))
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexs z himp hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := congrArg Prod.fst hyk
  rw [h1, (Reasoning.importRoute_network himp).1, (Reasoning.exportRoute_network hexp).1, hbn]

/-! ## The CB-graph -/

/-- The CB-edge of the link `l` into router `d`. -/
def mkEdge (d : Fin N.size) (l : BgpLink) (h : l.sender < N.size) : Edge N.size Idx :=
  { src := ⟨l.sender, h⟩, prem := .route, dst := d, own := [.conn], concl := .route }

end PrefixProof

open PrefixProof

/-- The CB-edges of the links that `edge` picks. -/
def Network.prefixEdges (N : Network) (edge : Fin N.size → BgpLink → Bool) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun d => N.routers[d].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size ∧ l.sender ≠ d.val ∧ edge d l = true then some (mkEdge d l h.1) else none

/-- The CB-roots: `conn` at every router, `route` at the routers that `root` picks. -/
def Network.prefixRoots (N : Network) (root : Fin N.size → Bool) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
  ((List.finRange N.size).filter root).map fun c => { router := c, own := [.conn], concl := .route }

namespace PrefixProof

variable {N : Network} {Adm : Fin N.size → Input → Prop} {p : Prefix} (G : PrefixProof N Adm p)

theorem mem_prefixEdges {edge : Fin N.size → BgpLink → Bool} {e : Edge N.size Idx} :
    e ∈ N.prefixEdges edge ↔ ∃ d : Fin N.size, ∃ l ∈ N.routers[d].bgpLinks, ∃ h : l.sender < N.size,
      l.sender ≠ d.val ∧ edge d l = true ∧ e = mkEdge d l h := by
  simp only [Network.prefixEdges, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨d, _, l, hl, hh⟩
    split at hh
    · rename_i h
      cases hh
      exact ⟨d, l, Array.mem_toList_iff.mp hl, h.1, h.2.1, h.2.2, rfl⟩
    · cases hh
  · rintro ⟨d, l, hl, h, hne, he, rfl⟩
    exact ⟨d, List.mem_finRange d, l, Array.mem_toList_iff.mpr hl, by simp [h, hne, he]⟩

theorem mem_prefixRoots {root : Fin N.size → Bool} {r : Root N.size Idx} :
    r ∈ N.prefixRoots root ↔ (∃ v, r = { router := v, own := [], concl := .conn }) ∨
      ∃ c, root c = true ∧ r = { router := c, own := [.conn], concl := .route } := by
  simp only [Network.prefixRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩

/-- **The CB-graph** of the proof. -/
def graph : SystemCBGraph N.system Adm Idx {} where
  Inv v X := KeepsBlockP (only p) (G.P v.val) X
  Q := Q N p
  roots := N.prefixRoots G.root
  edges := N.prefixEdges G.edge
  edge_ne e he := by
    obtain ⟨d, l, _, h, hne, _, rfl⟩ := mem_prefixEdges.mp he
    intro heq
    exact hne (congrArg Fin.val heq)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, hup⟩ := update_ok N (Network.stepCheck_of_plainBgp G.plain) v Y x
      (G.input_nextHop v x hx)
    show KeepsBlockP (only p) (G.P v.val) (N.system.update v Y x)
    rw [hup]
    exact G.step_keeps hst (G.keeps_states hY) hx
  root_update r hr Y x hx hY hown := by
    rcases mem_prefixRoots.mp hr with ⟨v, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨st, hst, hup⟩ := update_ok N (Network.stepCheck_of_plainBgp G.plain) v Y x
        (G.input_nextHop v x hx)
      show Q N p v .conn (N.system.update v Y x)
      rw [hup]
      exact fun ip hip => connects_after hst ((Network.plainRouter_of G.plain v).connects ip hip)
    · exact G.root_update hc Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨d, l, hl, h, _, hok, rfl⟩ := mem_prefixEdges.mp he
    exact G.edge_update hl h hok Y x hx hY hsrc (hown .conn (by simp [mkEdge]))

end PrefixProof

/-! ## Reachability, by computation -/

/-- One round: the routers in `known`, and those with an edge from one. -/
def Network.reachStep (N : Network) (edge : Fin N.size → BgpLink → Bool) (known : Array Bool) :
    Array Bool :=
  Array.ofFn fun d : Fin N.size => known.getD d.val false || N.routers[d].bgpLinks.any fun l =>
    known.getD l.sender false && decide (l.sender < N.size) && l.sender != d.val && edge d l

/-- The routers that at most `k` edges reach from the roots. -/
def Network.reach (N : Network) (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool) :
    Nat → Array Bool
  | 0 => Array.ofFn root
  | k + 1 => N.reachStep edge (N.reach root edge k)

/-- The roots reach every router in `target` by at most `k` edges. A closed check, for
`native_decide`. -/
def Network.reaches (N : Network) (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool)
    (k : Nat) (target : Fin N.size → Bool) : Bool :=
  let known := N.reach root edge k
  (List.finRange N.size).all fun v => !target v || known.getD v.val false

namespace PrefixProof

variable {N : Network} {Adm : Fin N.size → Input → Prop} {p : Prefix}

theorem conn_connected (root : Fin N.size → Bool) (E : List (Edge N.size Idx)) (v : Fin N.size) :
    Connected (N.prefixRoots root) E v .conn :=
  Connected.root (R := N.prefixRoots root) (E := E) { router := v, own := [], concl := .conn }
    (mem_prefixRoots.mpr (Or.inl ⟨v, rfl⟩)) (by simp)

theorem getD_ofFn {n : Nat} {f : Fin n → Bool} {k : Nat} (h : (Array.ofFn f).getD k false = true) :
    ∃ hk : k < n, f ⟨k, hk⟩ = true := by
  by_cases hk : k < n
  · refine ⟨hk, ?_⟩
    simpa [Array.getD, hk] using h
  · simp [Array.getD, hk] at h

theorem reach_connected (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool) :
    ∀ k (v : Fin N.size), (N.reach root edge k).getD v.val false = true →
      Connected (N.prefixRoots root) (N.prefixEdges edge) v .route
  | 0, v, h => by
    obtain ⟨_, h⟩ := getD_ofFn h
    exact Connected.root (R := N.prefixRoots root) (E := N.prefixEdges edge)
      { router := v, own := [.conn], concl := .route } (mem_prefixRoots.mpr (Or.inr ⟨v, h, rfl⟩))
      (by intro j hj; simp at hj; subst hj; exact conn_connected root _ v)
  | k + 1, v, h => by
    obtain ⟨_, h⟩ := getD_ofFn h
    simp only [Bool.or_eq_true, Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨l, hl, ⟨⟨hk, hlt⟩, hne⟩, he⟩
    · exact reach_connected root edge k v h
    · exact Connected.edge (mkEdge v l hlt) (mem_prefixEdges.mpr ⟨v, l, hl, hlt, hne, he, rfl⟩)
        (reach_connected root edge k ⟨l.sender, hlt⟩ hk)
        (by intro j hj; simp [mkEdge] at hj; subst hj; exact conn_connected root _ v)

/-- **Reaching the prefix**: when the roots reach the routers in `target` by edges, then, eventually
and forever, each of them selects a route for the prefix, and every route that any router selects
for it is in the router's interface. -/
theorem eventuallyStable (G : PrefixProof N Adm p) (k : Nat) (target : Fin N.size → Bool)
    (hreach : N.reaches G.root G.edge k target = true) (φ : N.system.States → Prop)
    (hφ : ∀ X : N.system.States, (∀ v, target v = true → ∃ r ∈ (X v).bgpBest, r.network = p) →
      (∀ v : Fin N.size, ∀ r ∈ (X v).bgpBest, r.network = p → G.P v.val r) → φ X) :
    N.system.EventuallyStable Adm N.init φ := by
  refine G.graph.eventuallyStable (fun _ => keepsBlockP_empty)
    (((List.finRange N.size).filter target).map fun v => (v, .route)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hf
    obtain ⟨v, hv, rfl⟩ := hf
    simp only [Network.reaches, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true'] at hreach
    rcases hreach v with h | h
    · rw [hv] at h; cases h
    · exact reach_connected _ _ k v h
  · intro Y hY hQ
    refine hφ Y (fun v hv => ?_) fun v r hr hn => ?_
    · obtain ⟨m, hm, hmn, _⟩ := hQ (v, .route) (by simp [hv])
      exact ⟨m, hm, hmn⟩
    · exact (Every.ofKeepsP (hY v)).2.2.1 r hr (inBlock_only.mpr hn)

end PrefixProof

/-! ## Failures: disjoint paths, by computation -/

/-- What can fail on a path: a link, or a root's announcement. -/
inductive Loss (n : Nat) where
  | link (u v : Fin n)
  | root (v : Fin n)
  deriving DecidableEq, Repr, Hashable

/-- The loss `x` touches the link or root `y` of a path: the same root, or the same link up to
direction. -/
def Loss.touches {n : Nat} : Loss n → Loss n → Bool
  | .link u v, .link a b => (u == a && v == b) || (u == b && v == a)
  | .root u, .root v => u == v
  | _, _ => false

/-- What a path of routers, from a root on, relies on. -/
def pathLosses {n : Nat} : List (Fin n) → List (Loss n)
  | [] => []
  | v :: vs => .root v :: go v vs
where
  go : Fin n → List (Fin n) → List (Loss n)
  | _, [] => []
  | u, v :: vs => .link u v :: go v vs

/-- `vs` goes on from router `u` by edges, and ends at `t`. -/
def Network.pathFrom (N : Network) (edge : Fin N.size → BgpLink → Bool) (t : Fin N.size) :
    Fin N.size → List (Fin N.size) → Bool
  | u, [] => u == t
  | u, v :: vs => u != v && N.routers[v].bgpLinks.any (fun l => l.sender == u.val && edge v l) &&
      N.pathFrom edge t v vs

/-- For every router in `target`, `paths` gives more than `k` paths from roots to it, by edges, no two of
which share a link or a root. A closed check, for `native_decide`; `paths` need not be trusted. -/
def Network.pathsOk (N : Network) (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool)
    (k : Nat) (target : Fin N.size → Bool) (paths : Fin N.size → List (List (Fin N.size))) : Bool :=
  (List.finRange N.size).all fun t => !target t || (decide (k < (paths t).length) &&
    (paths t).all (fun path => match path with
      | [] => false
      | c :: vs => root c && N.pathFrom edge t c vs) &&
    pairwiseB (fun a b => (pathLosses a).all fun x => (pathLosses b).all fun y => !x.touches y) (paths t))
where
  pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (r a) && pairwiseB r as

/-- A greedy search for disjoint paths to `t`, to give to `pathsOk`: shortest first, each avoiding the
links and roots of those before. Not trusted. -/
def Network.findPaths (N : Network) (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool)
    (count : Nat) (t : Fin N.size) : List (List (Fin N.size)) :=
  (List.range count).foldl (init := []) fun found _ =>
    let used : List (Loss N.size) := found.flatMap pathLosses
    match search used N.size [[t]] [t] with
    | some path => found ++ [path]
    | none => found
where
  /-- Breadth first, backwards from the target. -/
  search (used : List (Loss N.size)) : Nat → List (List (Fin N.size)) → List (Fin N.size) → Option (List (Fin N.size))
  | 0, _, _ => none
  | fuel + 1, frontier, seen =>
    match frontier.find? fun path => match path with
        | c :: _ => root c && !used.any (Loss.touches (.root c))
        | [] => false with
    | some path => some path
    | none =>
      let (next, seen) := frontier.foldl (init := (([] : List (List (Fin N.size))), seen)) fun acc path =>
        match path with
        | [] => acc
        | v :: _ => N.routers[v].bgpLinks.foldl (init := acc) fun (next, seen) l =>
          if h : l.sender < N.size then
            let u : Fin N.size := ⟨l.sender, h⟩
            if edge v l && !seen.contains u && !used.any (Loss.touches (.link u v)) then
              ((u :: path) :: next, u :: seen) else (next, seen)
          else (next, seen)
      if next.isEmpty then none else search used fuel next.reverse seen

namespace PrefixProof

variable {N : Network} {Adm : Fin N.size → Input → Prop} {p : Prefix}

theorem Loss.touches_trans {n : Nat} {y a b : Loss n} (h1 : y.touches a = true) (h2 : y.touches b = true) :
    a.touches b = true := by
  cases y <;> cases a <;> cases b <;>
    simp only [Loss.touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h1 h2 ⊢
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · subst h1; subst h2; rfl

theorem pairwise_of_pairwiseB {α : Type} {r : α → α → Bool} : ∀ {l : List α},
    Network.pathsOk.pairwiseB r l = true → l.Pairwise fun a b => r a b = true
  | [], _ => .nil
  | a :: as, h => by
    simp only [Network.pathsOk.pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (pairwise_of_pairwiseB h.2)

theorem conn_avoiding (root : Fin N.size → Bool) (F : List (Fin N.size × Fin N.size))
    (E : List (Edge N.size Idx)) (v : Fin N.size) :
    Connected (avoiding Root.links F (N.prefixRoots root)) E v .conn := by
  have hmem : ({ router := v, own := [], concl := .conn } : Root N.size Idx) ∈
      avoiding Root.links F (N.prefixRoots root) :=
    mem_avoiding.mpr ⟨mem_prefixRoots.mpr (Or.inl ⟨v, rfl⟩), by intro x hx; simp [Root.links] at hx⟩
  exact Connected.root _ hmem (by simp)

/-- A path of edges that avoids the failed links connects its end when its start is connected. -/
theorem pathFrom_connected (root : Fin N.size → Bool) (edge : Fin N.size → BgpLink → Bool)
    {F : List (Fin N.size × Fin N.size)} (hF : ∀ x ∈ F, x.1 ≠ x.2) {t : Fin N.size} :
    ∀ (vs : List (Fin N.size)) (u : Fin N.size), N.pathFrom edge t u vs = true →
      (∀ a b, Loss.link a b ∈ pathLosses.go u vs → (a, b) ∉ F) →
      Connected (avoiding Root.links F (N.prefixRoots root)) (avoiding Edge.links F (N.prefixEdges edge)) u .route →
      Connected (avoiding Root.links F (N.prefixRoots root)) (avoiding Edge.links F (N.prefixEdges edge)) t .route
  | [], u, h, _, hu => by
    simp only [Network.pathFrom, beq_iff_eq] at h
    exact h ▸ hu
  | v :: vs, u, h, hav, hu => by
    simp only [Network.pathFrom, Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true', beq_iff_eq] at h
    obtain ⟨⟨hne, l, hl, hs, he⟩, hrest⟩ := h
    have hlt : l.sender < N.size := hs ▸ u.isLt
    have hu' : (⟨l.sender, hlt⟩ : Fin N.size) = u := Fin.ext hs
    refine pathFrom_connected root edge hF vs v hrest (fun a b h => hav a b (List.mem_cons_of_mem _ h)) ?_
    have hself : (v, v) ∉ F := fun h => hF _ h rfl
    refine Connected.edge (mkEdge v l hlt) (mem_avoiding.mpr ⟨mem_prefixEdges.mpr
      ⟨v, l, hl, hlt, fun h => hne (Fin.ext (hs ▸ h)), he, rfl⟩, ?_⟩) (by rw [← hu'] at hu; exact hu) ?_
    · intro x hx
      simp only [Edge.links, mkEdge, List.mem_cons, List.not_mem_nil, or_false, hu', List.map_cons,
        List.map_nil] at hx
      rcases hx with rfl | hx
      · exact hav u v (List.mem_cons_self ..)
      · have : x = (v, v) := by simpa using hx
        exact this ▸ hself
    · intro j hj
      simp [mkEdge] at hj; subst hj
      exact conn_avoiding root F _ v

/-- The lost links and roots, fewer than the disjoint paths, leave one path. -/
theorem connected_of_paths {root : Fin N.size → Bool} {edge : Fin N.size → BgpLink → Bool} {k : Nat}
    {target : Fin N.size → Bool} {paths : Fin N.size → List (List (Fin N.size))}
    (hpaths : N.pathsOk root edge k target paths = true) {F₀ : List (Fin N.size × Fin N.size)}
    {W : List (Fin N.size)} (hk : F₀.length + W.length ≤ k) {root' : Fin N.size → Bool}
    (hroot : ∀ c, root c = true → c ∉ W → root' c = true) {F : List (Fin N.size × Fin N.size)}
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, x = y ∨ x = (y.2, y.1)) {t : Fin N.size}
    (ht : target t = true) :
    Connected (avoiding Root.links F (N.prefixRoots root')) (avoiding Edge.links F (N.prefixEdges edge))
      t .route := by
  simp only [Network.pathsOk, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hpaths
  rcases hpaths t with h | ⟨⟨hlen, hok⟩, hdis⟩
  · rw [ht] at h; cases h
  let T : Loss N.size → List (Fin N.size) → Bool := fun y path => (pathLosses path).any fun x => y.touches x
  let losses : List (Loss N.size) := F₀.map (fun x => .link x.1 x.2) ++ W.map .root
  obtain ⟨path, hpath, hfree⟩ := exists_untouched T
    (D := fun a b => ((pathLosses a).all fun x => (pathLosses b).all fun y => !x.touches y) = true)
    (by
      intro y a b hab ha hb
      simp only [T, List.any_eq_true] at ha hb
      obtain ⟨x, hx, hyx⟩ := ha
      obtain ⟨z, hz, hyz⟩ := hb
      simp only [List.all_eq_true, Bool.not_eq_true'] at hab
      have := hab x hx z hz
      rw [Loss.touches_trans hyx hyz] at this
      cases this)
    losses (paths t) (pairwise_of_pairwiseB hdis) (by simp only [losses, List.length_append, List.length_map]; omega)
  have hp := hok path hpath
  cases path with
  | nil => cases hp
  | cons c vs =>
    simp only [Bool.and_eq_true] at hp
    have hcW : c ∉ W := by
      intro hc
      have := hfree (.root c) (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      simp [T, pathLosses, Loss.touches] at this
    refine pathFrom_connected root' edge (fun x hx => (hF x hx).1) vs c hp.2 ?_ ?_
    · intro a b hab hmem
      obtain ⟨_, y, hy, hxy⟩ := hF _ hmem
      have := hfree (.link y.1 y.2) (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
      simp only [T, List.any_eq_false, Bool.not_eq_true] at this
      have := this _ (List.mem_cons_of_mem _ hab)
      rcases hxy with h | h
      · rw [← h] at this; simp [Loss.touches] at this
      · obtain ⟨y1, y2⟩ := y
        cases h; simp [Loss.touches] at this
    · refine Connected.root { router := c, own := [.conn], concl := .route }
        (mem_avoiding.mpr ⟨mem_prefixRoots.mpr (Or.inr ⟨c, hroot c hp.1 hcW, rfl⟩), ?_⟩) ?_
      · intro x hx
        have : x = (c, c) := by simpa [Root.links] using hx
        exact this ▸ fun h => (hF _ h).1 rfl
      · intro j hj
        simp at hj; subst hj
        exact conn_avoiding root' F _ c

/-- **Reaching the prefix despite failures**: when links fail (`F`: up to direction, those in `F₀`) and
some roots do not get their announcement (`W`), at most `k` together, and more than `k` disjoint paths lead
from roots to each router in `target` (`Network.pathsOk`, computed), then, eventually and forever, each of
these routers selects a route for the prefix, and every route that any router selects for it is in the
router's interface. `root` picks the routers that are roots when nothing is lost; the proof `G`, made for
what is admitted when the announcements of `W` are lost, need only have the others as roots. -/
theorem eventuallyStableExcept (G : PrefixProof N Adm p) {root : Fin N.size → Bool} {k : Nat}
    {target : Fin N.size → Bool} {paths : Fin N.size → List (List (Fin N.size))}
    (hpaths : N.pathsOk root G.edge k target paths = true) (F₀ : List (Fin N.size × Fin N.size))
    (W : List (Fin N.size)) (hk : F₀.length + W.length ≤ k)
    (hroot : ∀ c, root c = true → c ∉ W → G.root c = true) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, x = y ∨ x = (y.2, y.1)) (φ : N.system.States → Prop)
    (hφ : ∀ X : N.system.States, (∀ v, target v = true → ∃ r ∈ (X v).bgpBest, r.network = p) →
      (∀ v : Fin N.size, ∀ r ∈ (X v).bgpBest, r.network = p → G.P v.val r) → φ X) :
    N.system.EventuallyStableExcept F Adm N.init φ := by
  refine G.graph.eventuallyStableExcept (fun _ => keepsBlockP_empty) F
    (((List.finRange N.size).filter target).map fun v => (v, .route)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hf
    obtain ⟨v, hv, rfl⟩ := hf
    exact connected_of_paths hpaths hk hroot hF hv
  · intro Y hY hQ
    refine hφ Y (fun v hv => ?_) fun v r hr hn => ?_
    · obtain ⟨m, hm, hmn, _⟩ := hQ (v, .route) (by simp [hv])
      exact ⟨m, hm, hmn⟩
    · exact (Every.ofKeepsP (hY v)).2.2.1 r hr (inBlock_only.mpr hn)

end PrefixProof

end LeanBatfish.Model
