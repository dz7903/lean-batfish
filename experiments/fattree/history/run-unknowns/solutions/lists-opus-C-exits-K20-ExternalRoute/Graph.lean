import experiments.fattree.runs.trial.Facts

/-!
# The converges-before graph

For the external prefix `p` announced for the tenants `S`:

* the invariant of router `v` is `KeepsBlockP` for the block of `p`, with the interface `Ifc S v`
  (the route came from the WAN, has gone down unless at a core, is for the tenants `S`, and
  has no AS of the routers below it on its path), and every route is usable for forwarding;
* the converged predicates are `conn` (the addresses of the router's BGP peers resolve in its
  main RIB) and `has` (the router selects a route for `p`, active in its main RIB);
* CB-roots: every router reaches `conn` in any update; a core with `conn` reaches `has`, from
  the WAN's announcement;
* CB-edges: down a link whose policies test only tenants outside `S`, `has` of the sender and
  `conn` of the receiver give `has` of the receiver.

The conditions about the routes a link carries are the solver's (`LinkVcs`, from the tables of
`Defs`, and the WAN imports of `Wan`).
-/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph Std.WP

attribute [local irreducible] network snapshot

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## The link conditions, as the graph uses them -/

/-- What a link carries of a route of its sender. -/
def xferC (x : Nat × Nat × Bgp.Session) (r : Route) : EvalM (Option Route) :=
  transfer (configAt snapshot x.1) (configAt snapshot x.2.1) x.2.2 r

/-- The conditions of the links that the solver proves (`Links`). -/
structure LinkVcs : Prop where
  up : ∀ x ∈ upLinks, ∀ r, BaseI true r →
    Triple (xferC x r) True (fun o => o = none) (fun _ => True)
  keep : ∀ t, 1 ≤ t → t ≤ 8 → ∀ x ∈ downLinks, ∀ c r, BaseI (downOf x.1) r → TenI t c r →
    Triple (xferC x r) True (fun o => ∀ z, o = some z → BaseI true z ∧ TenI t c z)
      (fun _ => True)
  asK : ∀ x ∈ coreDownLinks, ∀ r, BaseI false r → NoASI edgeASes r →
    Triple (xferC x r) True (fun o => ∀ z, o = some z → NoASI edgeASes z) (fun _ => True)
  deliver : ∀ x ∈ downLinks, ∀ r, BaseI (downOf x.1) r → NoTenI (tenK x) r →
    NoASI [x.2.2.localAs] r → NoExpI r →
    Triple (xferC x r) True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip x.2.2.remoteIp)
      (fun _ => False)

/-! ## More facts by computation -/

theorem tier_le : ∀ i : Fin network.size, tierOf i ≤ 2 := by native_decide

theorem links_adjacent :
    allLinks.all (fun x => tierOf x.1 == tierOf x.2.1 + 1 || tierOf x.1 + 1 == tierOf x.2.1) =
      true := by native_decide

theorem ases_big : (aggrASes ++ edgeASes).all (4200000000 ≤ ·) = true := by native_decide

/-! ## Generic facts -/

theorem triple_and {α : Type} {x : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (h1 : Triple x True Q E) (h2 : Triple x True R E) : Triple x True (fun a => Q a ∧ R a) E := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => ⟨Triple.iff.mp h1 trivial, Triple.iff.mp h2 trivial⟩
  | error m => exact Triple.iff.mpr fun _ => Triple.iff.mp h1 trivial

theorem triple_imp {α : Type} {x : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (h : Triple x True Q E) (hQR : ∀ a, Q a → R a) : Triple x True R E := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp h trivial)
  | error m => exact Triple.iff.mpr fun _ => Triple.iff.mp h trivial

theorem fin_getElem (i : Fin network.size) :
    network.routers[i] = network.routers[i.val]! := by
  rw [getElem!_pos network.routers i.val i.isLt]
  rfl

theorem mem_allLinks {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (l.sender, v.val, l.session) ∈ allLinks := by
  unfold allLinks
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [← fin_getElem]
  exact List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩

theorem allLinks_mem {x : Nat × Nat × Bgp.Session} (hx : x ∈ allLinks) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, x = (l.sender, v.val, l.session) := by
  unfold allLinks at hx
  obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
  have hv := List.mem_range.mp hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  refine ⟨⟨v, hv⟩, l, ?_, rfl⟩
  rw [fin_getElem]
  exact Array.mem_toList_iff.mp hl

theorem noAS_mem {L : List Nat} {p : AsPath} (h : NoAS L p) {a : Nat} (ha : a ∈ L) :
    Bgp.AsPath.containsAs p a = false := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact ih h.2 ha

/-- A path whose ASes are all below the fabric's has none of a list of the fabric's ASes. -/
theorem noAS_of_small {L : List Nat} (hL : L.all (4200000000 ≤ ·) = true) {p : AsPath}
    (hp : ∀ s ∈ p, ∀ a ∈ s.asns, a < 4200000000) : NoAS L p := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    refine ⟨?_, ih hL.2⟩
    unfold Bgp.AsPath.containsAs
    rw [Array.any_eq_false]
    intro s hs
    unfold Bgp.AsSet.contains
    intro hc
    have h1 : x < 4200000000 := hp p[s] (Array.getElem_mem hs) x (Array.contains_iff_mem.mp hc)
    omega

/-! ## The graph -/

section
variable (p : Prefix) (S : List Nat)

/-- The block of the external prefix. -/
def blk : Prefix → Bool := fun q => q == p

/-- The routes router `v` may hold for `p`. -/
def Ifc (v : Nat) (r : Route) : Prop :=
  BaseI (downOf v) r ∧ ForTenants S r ∧ (tierOf v = 2 → NoASI aggrASes r) ∧
    (tierOf v ≠ 0 → NoASI edgeASes r)

/-- What the WAN announces for `p`. -/
def Menu (_ : Nat) (ip : Ip) (x : Route) : Prop :=
  InOrder S x ∧ ∃ net asPath cs med origin, x = announcement ip net asPath cs med origin

def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP (blk p) (Ifc S v) X ∧ AllFwd X

inductive Pi where
  | conn
  | has
  deriving DecidableEq, Repr, Hashable

def Q (v : Fin network.size) : Pi → RouterState → Prop
  | .conn, X =>
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (∀ e ∈ network.routers[v].externalPeers, Bgp.resolvable (Rib.ofRoutes X.main) e.1 = true)
  | .has, X => ∃ y ∈ X.bgpBest, y.network = p ∧ (Rib.ofRoutes X.main).isActive y = true

end

def roots : List (Root network.size Pi) :=
  (List.finRange network.size).flatMap fun (v : Fin network.size) =>
    if tierOf v.val = 2 then [{ router := v, concl := .conn }, { router := v, own := [.conn], concl := .has }]
    else [{ router := v, concl := .conn }]

/-- The links down with the tenants their policies test. -/
def downK : List ((Nat × Nat × Bgp.Session) × List Nat) := downLinks.map fun x => (x, tenK x)

/-- The edge of a link down, if its policies test no tenant of `S`. -/
def edgeOf (S : List Nat) (y : (Nat × Nat × Bgp.Session) × List Nat) : Option (Edge network.size Pi) :=
  let x := y.1
  if h : x.1 < network.size ∧ x.2.1 < network.size then
    if y.2.all (fun t => !S.contains t) then
      some { src := ⟨x.1, h.1⟩, prem := .has, dst := ⟨x.2.1, h.2⟩, own := [.conn], concl := .has }
    else none
  else none

def edges (S : List Nat) : List (Edge network.size Pi) := downK.filterMap (edgeOf S)

/-- The edge routers, each with `has`. -/
def targets : List (Fin network.size × Pi) :=
  ((List.finRange network.size).filter fun (v : Fin network.size) => tierOf v.val = 0).map fun v => (v, .has)

/-- The tenant lists of the theorem: one or two tenants. -/
def allS : List (List Nat) :=
  (List.range' 1 8).flatMap fun a => [a] :: (List.range' 1 8).map fun b => [a, b]

/-- **The chain certificates**, found by `findChains` and checked by `chainsOk`. -/
def chainsFor (S : List Nat) : Bool :=
  let E := edges S
  let srch := Search.make roots E
  targets.all fun f => chainsOk roots E 0 f.1 f.2 (srch.findChains 1 f.1 f.2)

theorem chains_ok : allS.all chainsFor = true := by
  native_decide

theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    S ∈ allS := by
  have hall0 : (List.range' 1 8).all (fun a => decide ([a] ∈ allS) &&
      (List.range' 1 8).all fun b => decide ([a, b] ∈ allS)) = true := by native_decide
  have hall : ∀ a, a < 9 → 1 ≤ a → ([a] ∈ allS ∧ ∀ b, b < 9 → 1 ≤ b → [a, b] ∈ allS) := by
    intro a ha ha1
    have h := List.all_eq_true.mp hall0 a (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1, fun b hb hb1 => h.2 b (List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩)⟩
  match S, hne, h2 with
  | [a], _, _ =>
    have := hS a (by simp)
    exact (hall a (by omega) this.1).1
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    exact (hall a (by omega) ha.1).2 b (by omega) hb.1
  | _ :: _ :: _ :: _, _, h => simp at h

theorem connected_targets {S : List Nat} (hS : S ∈ allS) :
    ∀ f ∈ targets, Connected roots (edges S) f.1 f.2 := by
  intro f hf
  have h := List.all_eq_true.mp (List.all_eq_true.mp chains_ok S hS) f hf
  have := connected_of_chainsOk (F := []) h [] (by simp) (by simp)
  simpa using this

/-! ## The structure of the routers -/

theorem bgp_of (v : Fin network.size) : ∃ pr, network.routers[v].bgp = some pr ∧
    pr.aggregates = #[] ∧ (Bgp.ribSettings pr).multipath = false := by
  have h := shapeB_all v
  unfold shapeB at h
  simp only [Bool.and_eq_true] at h
  have hb := h.1.2
  split at hb
  · rename_i pr hpr
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hb
    exact ⟨pr, hpr, hb.1, hb.2⟩
  · cases hb

theorem empties (v : Fin network.size) :
    network.routers[v].announcements = #[] ∧ network.routers[v].conditionalStatics = #[] ∧
    network.routers[v].vrf.generatedRoutes = #[] ∧ network.routers[v].ospfLocal = #[] ∧
    network.routers[v].isisLocal1 = #[] ∧ network.routers[v].isisLocal2 = #[] ∧
    network.routers[v].ospf = none ∧ network.routers[v].isis = none ∧
    network.routers[v].ospfLinks = #[] ∧ network.routers[v].isisLinks = #[] ∧
    fwdRouterB network.routers[v] = true := by
  have h := shapeB_all v
  unfold shapeB at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem links_of (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks,
    l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] := by
  have h := shapeB_all v
  unfold shapeB at h
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, Bool.not_eq_true',
    Array.isEmpty_iff] at h
  intro l hl
  have := h.2 l hl
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem states_eq (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states
  rw [dite_eq_left]

theorem states_idx (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [states_eq Y (by rw [index_eq]; exact v.isLt)]
  congr 1
  exact Fin.ext (index_eq v)

theorem getElem?_sender (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    network.routers[l.sender]? =
      some network.routers[(⟨l.sender, (links_of v l hl).1⟩ : Fin network.size)] := by
  rw [Array.getElem?_eq_getElem (links_of v l hl).1]
  rfl

/-! ## The interface -/

theorem ifc_bgp {S : List Nat} {v : Nat} {r : Route} (h : Ifc S v r) : r.isBgpRoute = true := by
  obtain ⟨⟨hg, _, a, ha, _⟩, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem tenI_of {S : List Nat} {r : Route} (h : ForTenants S r) {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8)
    (hb : r.bgp.isSome = true) : TenI t (decide (t ∈ S)) r := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨a, ha, ?_⟩
  have := h t h1 h8
  simp only [communitiesOf, ha, Option.map_some, Option.getD_some] at this
  rw [tc_eq h1 h8]
  by_cases ht : t ∈ S
  · simp [ht, this.mpr ht]
  · simp only [ht, decide_false]
    cases hc : a.communities.contains (tenantTag t)
    · rfl
    · exact absurd (this.mp hc) ht

theorem forTenants_of {S : List Nat} {r : Route}
    (h : ∀ t, 1 ≤ t → t ≤ 8 → TenI t (decide (t ∈ S)) r) : ForTenants S r := by
  intro t h1 h8
  obtain ⟨a, ha, hc⟩ := h t h1 h8
  simp only [communitiesOf, ha, Option.map_some, Option.getD_some]
  rw [← tc_eq h1 h8, hc]
  simp

/-! ## The external prefix is not one of the fabric's -/

theorem or_and_not (x m : UInt32) : (x ||| m) &&& ~~~m = x &&& ~~~m := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not]
  ext i
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases x.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl

theorem line_false (b m c n a : UInt32) (hn : n = ~~~m) (ha : a = c &&& ~~~m)
    (hq : (b &&& n == a) = false) : (b ||| m == c ||| m) = false := by
  subst hn ha
  cases h : (b ||| m == c ||| m)
  · rfl
  · have h' : b ||| m = c ||| m := by simpa using h
    have := or_and_not b m
    rw [h', or_and_not c m] at this
    rw [← this] at hq
    simp at hq

theorem fab_of_external {p : Prefix} (hp : External p) : fabricList.permits p = false := by
  have h1 := hp _ (List.mem_cons_self ..)
  have h2 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  obtain ⟨⟨b⟩, ⟨len, hlen⟩⟩ := p
  simp only [Prefix.containsPrefix, Prefix.containsIp, Prefix.make, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h1 h2 h3 h4
  unfold RouteFilterList.permits
  rw [Array.find?_eq_none.mpr ?_]
  intro line hline
  unfold fabricList at hline
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hline
  simp only [Fin.mk_le_mk, decide_eq_false_iff_not, Nat.not_le] at h1 h2 h3 h4
  rcases hline with rfl | rfl | rfl | rfl <;>
    simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, decide_eq_true_eq]
  · rintro ⟨hc, hlo, -⟩
    rw [line_false b 16777215 167772160 _ _ (by decide) (by decide) (h1.resolve_left (by omega))] at hc
    cases hc
  · rintro ⟨hc, hlo, -⟩
    rw [line_false b 1048575 2886729728 _ _ (by decide) (by decide) (h2.resolve_left (by omega))] at hc
    cases hc
  · rintro ⟨hc, hlo, -⟩
    rw [line_false b 4194303 1681915904 _ _ (by decide) (by decide) (h3.resolve_left (by omega))] at hc
    cases hc
  · rintro ⟨hc, hlo, -⟩
    rw [line_false b 131071 3323068416 _ _ (by decide) (by decide) (h4.resolve_left (by omega))] at hc
    cases hc

/-! ## The WAN at the cores -/

theorem downOf_core {v : Nat} (h : tierOf v = 2) : downOf v = false := by simp [downOf, h]
theorem downOf_ne {v : Nat} (h : tierOf v ≠ 2) : downOf v = true := by simp [downOf, h]

theorem wanB_core (v : Fin network.size) (hc : tierOf v = 2) :
    network.routers[v].externalPeers.size = 1 ∧ 4200000000 ≤ (wanSess v).localAs ∧
    ((wanRes v).impPolicy = some wanTree0 ∨ (wanRes v).impPolicy = some wanTree1 ∨
      (wanRes v).impPolicy = some wanTree2) := by
  have h := wanB_all v
  unfold wanB at h
  simp only [hc, ite_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
  exact ⟨h.1.1, h.1.2, by rcases h.2 with (h | h) | h <;> simp [h]⟩

theorem wan_none (v : Fin network.size) (hc : tierOf v ≠ 2) :
    network.routers[v].externalPeers = #[] := by
  have h := wanB_all v
  unfold wanB at h
  simp only [hc, ite_false, Array.isEmpty_iff] at h
  exact h

theorem wan_peers (v : Fin network.size) (hc : tierOf v = 2) :
    ∀ e ∈ network.routers[v].externalPeers, e.2 = wanSess v := by
  intro e he
  have hsz := (wanB_core v hc).1
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem he
  have : i = 0 := by omega
  subst this
  unfold wanSess
  rw [← fin_getElem, getElem!_pos _ 0 (by omega)]

theorem wan_holds (v : Fin network.size) (hc : tierOf v = 2) {x : Route}
    {Q : Option Route → Prop} {E : String → Prop}
    (h : ∀ T, T = wanTree0 ∨ T = wanTree1 ∨ T = wanTree2 → (wanL (wanRes v).imp T).vcImport x Q E) :
    Holds (Bgp.importRoute (configAt snapshot v) (wanSess v) x) Q E := by
  apply import_sound none _ _ _ x Q E (by simp)
  show (wanRes v).vcImport x Q E
  rcases (wanB_core v hc).2.2 with hpol | hpol | hpol
  · have := h wanTree0 (by simp)
    unfold LinkRes.vcImport
    rw [hpol]
    exact this
  · have := h wanTree1 (by simp)
    unfold LinkRes.vcImport
    rw [hpol]
    exact this
  · have := h wanTree2 (by simp)
    unfold LinkRes.vcImport
    rw [hpol]
    exact this

theorem t_cases {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega

theorem big_aggr : aggrASes.all (4200000000 ≤ ·) = true := by
  have := ases_big
  simp only [List.all_append, Bool.and_eq_true] at this
  exact this.1

theorem big_edge : edgeASes.all (4200000000 ≤ ·) = true := by
  have := ases_big
  simp only [List.all_append, Bool.and_eq_true] at this
  exact this.2

section
variable {p : Prefix} {S : List Nat}

theorem inOrder_cs {S : List Nat} {ip : Ip} {net : Prefix} {path : AsPath} {cs : CommunitySet}
    {med : Nat} {origin : OriginType} (h : InOrder S (announcement ip net path cs med origin)) :
    (∀ t, 1 ≤ t → t ≤ 8 → cs.contains (tc t) = decide (t ∈ S)) ∧
    cs.contains downC = false ∧ cs.contains extC = false ∧ cs.contains noExpC = false ∧
    cs.contains noAdvC = false ∧ (∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000) := by
  obtain ⟨hT, hd, he, hx, hy, ha⟩ := h
  refine ⟨fun t h1 h8 => ?_, by rw [downC_eq]; exact hd, by rw [extC_eq]; exact he,
    by rw [noExpC_eq]; exact hx, by rw [noAdvC_eq]; exact hy, ha⟩
  have := hT t h1 h8
  simp only [communitiesOf, announcement, Option.map_some, Option.getD_some] at this
  rw [tc_eq h1 h8]
  by_cases ht : t ∈ S
  · simp [ht, this.mpr ht]
  · simp only [ht, decide_false]
    cases hc : cs.contains (tenantTag t)
    · rfl
    · exact absurd (this.mp hc) ht

theorem wan_keep (v : Fin network.size) (hc : tierOf v = 2) {ip : Ip} {s : Bgp.Session}
    (hmem : (ip, s) ∈ network.routers[v].externalPeers) {x : Route} (hm : Menu S v ip x)
    {y : Route} (hy : Bgp.importRoute network.routers[v].config s x = .ok (some y)) :
    Ifc S v y := by
  have hs : s = wanSess v := wan_peers v hc (ip, s) hmem
  subst hs
  rw [config_eq] at hy
  obtain ⟨hio, net, path, cs, med, origin, rfl⟩ := hm
  obtain ⟨hb, hd, he, hx, hy', ha⟩ := inOrder_cs hio
  have h := wan_holds v hc (x := announcement ip net path cs med origin)
    (Q := WanPost path (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (4 ∈ S))
      (decide (5 ∈ S)) (decide (6 ∈ S)) (decide (7 ∈ S)) (decide (8 ∈ S))) (E := fun _ => True)
    (by
      intro T hT
      rcases hT with rfl | rfl | rfl
      · exact wanKeep0 _ ip net path cs med origin _ _ _ _ _ _ _ _ (hb 1 (by omega) (by omega))
          (hb 2 (by omega) (by omega)) (hb 3 (by omega) (by omega)) (hb 4 (by omega) (by omega))
          (hb 5 (by omega) (by omega)) (hb 6 (by omega) (by omega)) (hb 7 (by omega) (by omega))
          (hb 8 (by omega) (by omega)) hd he hx hy'
      · exact wanKeep1 _ ip net path cs med origin _ _ _ _ _ _ _ _ (hb 1 (by omega) (by omega))
          (hb 2 (by omega) (by omega)) (hb 3 (by omega) (by omega)) (hb 4 (by omega) (by omega))
          (hb 5 (by omega) (by omega)) (hb 6 (by omega) (by omega)) (hb 7 (by omega) (by omega))
          (hb 8 (by omega) (by omega)) hd he hx hy'
      · exact wanKeep2 _ ip net path cs med origin _ _ _ _ _ _ _ _ (hb 1 (by omega) (by omega))
          (hb 2 (by omega) (by omega)) (hb 3 (by omega) (by omega)) (hb 4 (by omega) (by omega))
          (hb 5 (by omega) (by omega)) (hb 6 (by omega) (by omega)) (hb 7 (by omega) (by omega))
          (hb 8 (by omega) (by omega)) hd he hx hy')
  unfold Staged.Holds at h
  rw [hy] at h
  obtain ⟨hbase, t1, t2, t3, t4, t5, t6, t7, t8, a, ha', hpath⟩ := h y rfl
  refine ⟨by rw [downOf_core hc]; exact hbase, forTenants_of fun t h1 h8 => ?_,
    fun _ => ⟨a, ha', by rw [hpath]; exact noAS_of_small big_aggr ha⟩,
    fun _ => ⟨a, ha', by rw [hpath]; exact noAS_of_small big_edge ha⟩⟩
  rcases t_cases h1 h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem wan_deliver (v : Fin network.size) (hc : tierOf v = 2) (hp : External p)
    (hne : ∃ t ∈ S, 1 ≤ t ∧ t ≤ 8) {ip : Ip} {s : Bgp.Session}
    (hmem : (ip, s) ∈ network.routers[v].externalPeers) {x : Route} (hm : Menu S v ip x)
    (hnet : x.network = p) :
    ∃ z, Bgp.importRoute network.routers[v].config s x = .ok (some z) ∧ z.nextHop = .ip ip := by
  have hs : s = wanSess v := wan_peers v hc (ip, s) hmem
  subst hs
  rw [config_eq]
  obtain ⟨hio, net, path, cs, med, origin, rfl⟩ := hm
  obtain ⟨hb, hd, he, hx, hy', ha⟩ := inOrder_cs hio
  have hnet' : net = p := hnet
  subst hnet'
  have hfab := fab_of_external hp
  have has : Bgp.AsPath.containsAs path (wanRes v).imp.localAs = false :=
    (noAS_of_small (L := [(wanSess v).localAs]) (by simpa using (wanB_core v hc).2.1) ha).1
  have hten : cs.contains (.standard 4266393601) = true ∨ cs.contains (.standard 4266393602) = true ∨
      cs.contains (.standard 4266393603) = true ∨ cs.contains (.standard 4266393604) = true ∨
      cs.contains (.standard 4266393605) = true ∨ cs.contains (.standard 4266393606) = true ∨
      cs.contains (.standard 4266393607) = true ∨ cs.contains (.standard 4266393608) = true := by
    obtain ⟨t, ht, h1, h8⟩ := hne
    have := hb t h1 h8
    simp only [ht, decide_true] at this
    rcases t_cases h1 h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tc] at this <;> simp [this]
  have hd' : cs.contains downTag = false := by rw [← downC_eq]; exact hd
  have he' : cs.contains externalTag = false := by rw [← extC_eq]; exact he
  have h := wan_holds v hc (x := announcement ip net path cs med origin) (Q := WanGets ip)
    (E := fun _ => False)
    (by
      intro T hT
      rcases hT with rfl | rfl | rfl
      · exact wanDeliver0 _ ip net path cs med origin hd' he' has hfab hten
      · exact wanDeliver1 _ ip net path cs med origin hd' he' has hfab hten
      · exact wanDeliver2 _ ip net path cs med origin hd' he' has hfab hten)
  unfold Staged.Holds at h
  split at h
  · rename_i o ho
    obtain ⟨z, rfl, hz⟩ := h
    exact ⟨z, ho, hz⟩
  · exact h.elim

end

/-! ## What a link carries keeps the interfaces -/

theorem triple_forall8 {α : Type} {x : EvalM α} {Q : Nat → α → Prop} {E : String → Prop}
    (h : ∀ t, 1 ≤ t → t ≤ 8 → Triple x True (Q t) E) :
    Triple x True (fun a => ∀ t, 1 ≤ t → t ≤ 8 → Q t a) E := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ t h1 h8 => Triple.iff.mp (h t h1 h8) trivial
  | error m => exact Triple.iff.mpr fun _ => Triple.iff.mp (h 1 (by omega) (by omega)) trivial

section
variable {p : Prefix} {S : List Nat}

theorem send_triple (L : LinkVcs) (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {x : Route} (hx : Ifc S l.sender x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → Ifc S v z) (fun _ => True) := by
  have hmem := mem_allLinks hl
  have hadj := List.all_eq_true.mp links_adjacent _ hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hadj
  have hv2 := tier_le v
  have hs2' : tierOf l.sender ≤ 2 := tier_le ⟨l.sender, (links_of v l hl).1⟩
  rcases hadj with hd | hu
  · have hxd : (l.sender, v.val, l.session) ∈ downLinks := List.mem_filter.mpr ⟨hmem, by simp [hd]⟩
    have hk := triple_forall8 (x := xferC (l.sender, v.val, l.session) x) (E := fun _ => True)
      (fun t h1 h8 => L.keep t h1 h8 _ hxd (decide (t ∈ S)) x hx.1 (tenI_of hx.2.1 h1 h8
        (by obtain ⟨_, _, a, ha, _⟩ := hx.1; simp [ha])))
    by_cases hv0 : tierOf v = 0
    · refine triple_imp hk fun o ho z hz => ?_
      have h1 := fun t h1 h8 => (ho t h1 h8 z hz).2
      have hd1 : downOf v = true := downOf_ne (by omega)
      exact ⟨hd1 ▸ (ho 1 (by omega) (by omega) z hz).1,
        forTenants_of h1, fun h => by omega, fun h => absurd hv0 h⟩
    · have hs2 : tierOf l.sender = 2 := by omega
      have hxc : (l.sender, v.val, l.session) ∈ coreDownLinks :=
        List.mem_filter.mpr ⟨hxd, by simp [hs2]⟩
      have ha := L.asK _ hxc x (by rw [← downOf_core hs2]; exact hx.1) (hx.2.2.2 (by omega))
      refine triple_imp (triple_and hk ha) fun o ho z hz => ?_
      have h1 := fun t h1 h8 => (ho.1 t h1 h8 z hz).2
      have hd1 : downOf v = true := downOf_ne (by omega)
      exact ⟨hd1 ▸ (ho.1 1 (by omega) (by omega) z hz).1,
        forTenants_of h1, fun h => by omega, fun _ => ho.2 z hz⟩
  · have hxu : (l.sender, v.val, l.session) ∈ upLinks := List.mem_filter.mpr ⟨hmem, by simp [hu]⟩
    have hd1 : downOf l.sender = true := downOf_ne (by omega)
    have h := L.up _ hxu x (hd1 ▸ hx.1)
    refine triple_imp h fun o ho z hz => ?_
    rw [ho] at hz
    cases hz

/-! ## The conditions on a router -/

theorem base_outside (hp : External p) (v : Fin network.size) :
    ∀ y ∈ network.routers[v].base, ¬ InBlock (blk p) y := by
  intro y hy hin
  have hb := baseB_all v
  unfold baseB at hb
  simp only [Bool.and_eq_true, Array.all_eq_true', List.any_eq_true] at hb
  obtain ⟨q, hq, hcont⟩ := hb.1 y hy
  have hyp : y.network = p := by simpa [InBlock, blk] using hin
  rw [hyp, hp q hq] at hcont
  cases hcont

theorem blockRouterP (hp : External p) (L : LinkVcs) (v : Fin network.size) :
    BlockRouterP network (blk p) (fun i => Ifc S i) (Menu S) network.routers[v] := by
  obtain ⟨hann, hst, hgen, hol, hi1, hi2, hospf, hisis, _, _, _⟩ := empties v
  obtain ⟨pr, hpr, hagg, _⟩ := bgp_of v
  refine { base := fun y hy hin => absurd hin (base_outside hp v y hy), statics := ?_,
           generated := ?_, ospfLocal := ?_, isisLocal1 := ?_, isisLocal2 := ?_, ospfOwn := ?_,
           isisOwn := ?_, bgp := ?_ }
  · rw [hst]; simp
  · rw [hgen]; simp
  · rw [hol]; simp
  · rw [hi1]; simp
  · rw [hi2]; simp
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  · refine { announcements := by rw [hann]; simp, aggregates := ?_, origination := ?_,
             external := ?_, addPaths := ?_, generated := ?_, send := ?_ }
    · intro pr' hpr'
      rw [hpr] at hpr'
      cases hpr'
      rw [hagg]; simp
    · intro _ _ _ _ _ _ _ x hx _ y hy
      rw [redistribute_bgpRoute (ifc_bgp hx)] at hy
      cases hy
    · intro ip s hmem x hm _ y hy _
      rw [index_eq] at hm ⊢
      by_cases hc : tierOf v = 2
      · exact wan_keep v hc hmem hm hy
      · rw [wan_none v hc] at hmem
        simp at hmem
    · intro l hl _ _
      exact (links_of v l hl).2.1
    · intro l hl _ _
      rw [(links_of v l hl).2.2]; simp
    · intro l hl k hk x hx _
      rw [getElem?_sender v hl] at hk
      cases hk
      have ht := send_triple L v hl hx
      rw [← config_eq v, ← config_eq ⟨l.sender, (links_of v l hl).1⟩] at ht
      rw [index_eq]
      exact sendFitsP_of_bgp rfl (ifc_bgp hx) ht

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem announced_nh {x : Input} (h : ∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := h a ha
  rw [h]; rfl

theorem announced_fwd {x : Input} (h : ∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := h a ha
  rw [h]; rfl

theorem inv_step (hp : External p) (L : LinkVcs) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hadm : Announced network p S [] v x)
    (hY : ∀ w, Inv p S w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Inv p S v st := by
  obtain ⟨hann, hst', hgen, hol, hi1, hi2, hospf, hisis, hol', hil', hfwd⟩ := empties v
  constructor
  · have hold : KeepsBlockP (blk p) (Ifc S network.routers[v].index)
        (network.states Y network.routers[v].index) := by
      rw [states_idx, index_eq]; exact (hY v).1
    have hin : ∀ a ∈ x, InBlock (blk p) a.2 → Menu S network.routers[v].index a.1 a.2 :=
      fun a ha hin => ⟨hadm.2.1 a ha (by simpa [InBlock, blk] using hin), hadm.1 a ha⟩
    have ho : ∀ l ∈ network.routers[v].ospfLinks,
        KeepsBlockP (blk p) (Ifc S l.sender) (network.states Y l.sender) := by
      intro l hl; rw [hol'] at hl; simp at hl
    have hi : ∀ l ∈ network.routers[v].isisLinks,
        KeepsBlockP (blk p) (Ifc S l.sender) (network.states Y l.sender) := by
      intro l hl; rw [hil'] at hl; simp at hl
    have hb : ∀ l ∈ network.routers[v].bgpLinks,
        KeepsBlockP (blk p) (Ifc S l.sender) (network.states Y l.sender) := by
      intro l hl; rw [states_eq Y (links_of v l hl).1]
      exact (hY ⟨l.sender, (links_of v l hl).1⟩).1
    have := step_blockP (P := fun i => Ifc S i) (M := Menu S) hst (blockRouterP hp L v)
      hold hin ho hi hb
    rw [index_eq] at this
    exact this
  · refine step_fwd hst hfwd (fun k => ?_) (announced_fwd hadm.1)
    unfold Network.states
    split
    · exact (hY _).2
    · exact allFwd_empty

theorem inv_update (hp : External p) (L : LinkVcs) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hadm : Announced network p S [] v x)
    (hY : ∀ w, Inv p S w (Y w)) : Inv p S v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y x (announced_nh hadm.1)
  rw [heq]
  exact inv_step hp L v Y x hadm hY hst

end

/-! ## CB-roots and CB-edges -/

theorem make_of_containsIp {q : Prefix} {ip : Ip} (h : q.containsIp ip = true) :
    Prefix.make ip ⟨q.len.val, q.len.isLt⟩ = q := by
  obtain ⟨⟨a⟩, len⟩ := q
  simp only [Prefix.containsIp, beq_iff_eq] at h
  simp only [Prefix.make, h]

theorem resolvable_of_mem {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hcn : c.nonRouting = false) {ip : Ip} (hci : c.network.containsIp ip = true)
    (hf : ∀ y ∈ mainRib rs, y.nonForwarding = false) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  have hcoff : c ∈ rs.filter (!·.nonRouting) := Array.mem_filter.mpr ⟨hc, by simp [hcn]⟩
  obtain ⟨y, hy, hyn, -⟩ := bestBy_least (key := Rib.mainPreference) hcoff
  exact resolvable_mainRib hy (hf y hy) c.network.len.isLt
    (by rw [hyn]; exact (make_of_containsIp hci).symm)

section
variable {p : Prefix} {S : List Nat}

theorem conn_step (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hadm : Announced network p S [] v x) (hY : ∀ w, Inv p S w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Q p v .conn st := by
  have hf : AllFwd st := by
    refine step_fwd hst (empties v).2.2.2.2.2.2.2.2.2.2 (fun k => ?_) (announced_fwd hadm.1)
    unfold Network.states
    split
    · exact (hY _).2
    · exact allFwd_empty
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have key : ∀ ip, (∃ c ∈ network.routers[v].base, c.nonRouting = false ∧ c.network.containsIp ip = true) →
      Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
    rintro ip ⟨c, hc, hcn, hci⟩
    rw [hmain]
    exact resolvable_of_mem (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc))))) hcn hci
      (fun y hy => hf.tables.1 y (hmain ▸ hy))
  have hb := baseB_all v
  unfold baseB at hb
  simp only [Bool.and_eq_true, List.all_eq_true, Array.any_eq_true, List.mem_append,
    List.mem_map, Array.mem_toList_iff] at hb
  constructor
  · intro l hl
    obtain ⟨i, hi, hc⟩ := hb.2 l.session.remoteIp (Or.inl ⟨l, hl, rfl⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact key _ ⟨_, Array.getElem_mem hi, hc.1, hc.2⟩
  · intro e he
    obtain ⟨i, hi, hc⟩ := hb.2 e.1 (Or.inr ⟨e, he, rfl⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact key _ ⟨_, Array.getElem_mem hi, hc.1, hc.2⟩

theorem has_of_cand (hp : External p) (L : LinkVcs) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hinv : Inv p S v st) (hold : Inv p S v (Y v))
    (hc : ∀ pr cands, network.routers[v].bgp = some pr →
      network.routers[v].bgpCandidates network.routers pr (network.states Y)
        (network.states Y network.routers[v].index)
        (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands →
      ∃ c ∈ cands, c.network = p) :
    Q p v .has st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨pr, hpr, _, hmp⟩ := bgp_of v
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpr hbgp
  obtain ⟨c, hcm, hcp⟩ := hc pr cands hpr hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hcm
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbI : Ifc S v b := (Every.ofKeepsP hinv.1).2.2.1 b hb' (by simp [InBlock, blk, hbn, hcp])
  have hbnr : b.nonRouting = false := hbI.1.2.1
  obtain ⟨hann, hst', hgen, hol, hi1, hi2, hospf, hisis, hol', hil', hfwd⟩ := empties v
  have hbase : network.routers[v].base.all (outsideB (blk p) ·.network) = true := by
    simp only [Array.all_eq_true']
    intro y hy
    have := base_outside hp v y hy
    simpa [outsideB, InBlock] using this
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (P := fun i => Ifc S i) (M := Menu S) hst
    (blockRouterP hp L v) hbase (by rw [states_idx, index_eq]; exact hold.1)
    (fun l hl => by rw [hol'] at hl; simp at hl) (fun l hl => by rw [hil'] at hl; simp at hl)
  rw [hpr] at hmain
  have hexp : exposed (Bgp.ribSettings pr) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [hexp] at hmain
  obtain ⟨y, hy, hyp⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩), hbn.trans hcp,
      hbnr⟩
  rcases Array.mem_append.mp (mem_mainRib hy) with h | h
  · exact absurd (by simp [InBlock, blk, hyp]) (hoth y h)
  · refine ⟨y, (Array.mem_filter.mp h).1, hyp, ?_⟩
    rw [hmain]
    exact isActive_mainRib hy

end

theorem tier_host (v : Fin network.size) :
    tier (hostOf network v) = some (tierOf v) ∨ (tier (hostOf network v) = none ∧ tierOf v = 3) := by
  unfold tierOf hostOf
  rw [← fin_getElem]
  split <;> rename_i h <;> simp only [Fin.getElem_fin] at h ⊢ <;> simp [h]

theorem isCore_of (v : Fin network.size) (hc : tierOf v = 2) : IsCore network v := by
  rcases tier_host v with h | ⟨_, h3⟩
  · unfold IsCore; rw [h, hc]
  · omega

theorem tier_of_isEdge (v : Fin network.size) (he : IsEdge network v) : tierOf v = 0 := by
  unfold IsEdge at he
  rcases tier_host v with h | ⟨h, _⟩
  · rw [h] at he; simpa using he
  · rw [h] at he; cases he

section
variable {p : Prefix} {S : List Nat}

theorem has_root (hp : External p) (L : LinkVcs) (hne : ∃ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (v : Fin network.size) (hc : tierOf v = 2) (Y : Fin network.size → RouterState) (x : Input)
    (hadm : Announced network p S [] v x) (hY : ∀ w, Inv p S w (Y w))
    (hconn : Q p v .conn (Y v)) : Q p v .has (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y x (announced_nh hadm.1)
  rw [heq]
  refine has_of_cand hp L v Y x hst (inv_step hp L v Y x hadm hY hst) (hY v) ?_
  intro pr cands hpr hcands
  have hcore : IsCore network v := isCore_of v hc
  obtain ⟨a, ha, han, e, he, hea⟩ := hadm.2.2 hcore (by simp)
  have hm : Menu S v a.1 a.2 := ⟨hadm.2.1 a ha han, hadm.1 a ha⟩
  have he' : (a.1, e.2) ∈ network.routers[v].externalPeers := by
    rw [← hea]; exact he
  obtain ⟨z, hz, hzn⟩ := wan_deliver v hc hp hne he' hm han
  have hsz := (wanB_core v hc).1
  have hfind : network.routers[v].externalPeers.find? (·.1 == a.1) = some e := by
    obtain ⟨i, hi, hie⟩ := Array.getElem_of_mem he
    have : i = 0 := by omega
    subst this
    refine Array.find?_eq_some_iff_getElem.mpr ⟨by simp [hea], 0, hi, hie, fun j hj => by omega⟩
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hzn, states_idx]
    simp only [Bool.or_eq_true]
    right
    rw [← hea]
    exact hconn.2 e he
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e hfind z hz hres
  refine ⟨y, hy, ?_⟩
  have hnet := congrArg Prod.fst hyk
  simp only [sourceKey] at hnet
  rw [hnet, (Reasoning.importRoute_network hz).1, han]

theorem noTen_of {K : List Nat} {cs : CommunitySet} (h : ∀ t ∈ K, cs.contains (tc t) = false) :
    NoTen K cs := by
  induction K with
  | nil => trivial
  | cons t K ih =>
    exact ⟨h t (by simp), ih fun t' ht' => h t' (by simp [ht'])⟩

theorem mem_edges {S : List Nat} {e : Edge network.size Pi} (he : e ∈ edges S) :
    ∃ x ∈ downLinks, (tenK x).all (fun t => !S.contains t) = true ∧
      ∃ h : x.1 < network.size ∧ x.2.1 < network.size,
        e = { src := ⟨x.1, h.1⟩, prem := .has, dst := ⟨x.2.1, h.2⟩, own := [.conn], concl := .has } := by
  obtain ⟨y, hy, hye⟩ := List.mem_filterMap.mp he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  unfold edgeOf at hye
  simp only at hye
  split at hye
  · rename_i h
    split at hye
    · rename_i hall
      cases hye
      exact ⟨x, hx, hall, h, rfl⟩
    · cases hye
  · cases hye

theorem edge_vc (hp : External p) (L : LinkVcs) {e : Edge network.size Pi} (he : e ∈ edges S)
    (Y : Fin network.size → RouterState) (x : Input) (hadm : Announced network p S [] e.dst x)
    (hY : ∀ w, Inv p S w (Y w)) (hsrc : Q p e.src .has (Y e.src))
    (hown : Q p e.dst .conn (Y e.dst)) : Q p e.dst .has (network.system.update e.dst Y x) := by
  obtain ⟨x', hx', hdisj, hlt, rfl⟩ := mem_edges he
  obtain ⟨w, l, hl, hxl⟩ := allLinks_mem (List.mem_filter.mp hx').1
  subst hxl
  have hadm' : Announced network p S [] w x := hadm
  have hown' : Q p w .conn (Y w) := hown
  have hsrc' : Q p ⟨l.sender, hlt.1⟩ .has (Y ⟨l.sender, hlt.1⟩) := hsrc
  show Q p w .has (network.system.update w Y x)
  clear hadm hown hsrc
  have hsu : network.states Y l.sender = Y ⟨l.sender, hlt.1⟩ := states_eq Y hlt.1
  have hk := getElem?_sender w hl
  generalize hu : (⟨l.sender, hlt.1⟩ : Fin network.size) = u at hsrc' hsu hk
  have huv : u.val = l.sender := by rw [← hu]
  obtain ⟨b, hb, hbn, hact⟩ := hsrc'
  have hbI : Ifc S u b := (Every.ofKeepsP (hY u).1).2.2.1 b hb (by simp [InBlock, blk, hbn])
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok w Y x (announced_nh hadm'.1)
  rw [heq]
  refine has_of_cand hp L w Y x hst (inv_step hp L w Y x hadm' hY hst) (hY w) ?_
  intro pr cands hpr hcands
  have hd := List.mem_filter.mp hx'
  simp only [beq_iff_eq] at hd
  -- what the sender's best route satisfies
  obtain ⟨a, ha, hext, hdown, hnx, hna⟩ := hbI.1.2.2
  have hnoten : NoTenI (tenK (l.sender, w.val, l.session)) b := by
    refine ⟨a, ha, noTen_of fun t ht => ?_⟩
    obtain ⟨h1, h8⟩ := tenK_range ht
    have hnS : t ∉ S := by
      have := List.all_eq_true.mp hdisj t ht
      simpa using this
    obtain ⟨a', ha', hc⟩ := tenI_of hbI.2.1 h1 h8 (by simp [ha])
    rw [ha] at ha'
    cases ha'
    simpa [hnS] using hc
  have hnoas : NoASI [l.session.localAs] b := by
    by_cases h2 : tierOf l.sender = 2
    · obtain ⟨a', ha', hn⟩ := hbI.2.2.1 (by rw [huv]; exact h2)
      refine ⟨a', ha', noAS_mem hn ?_, trivial⟩
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hx', by simp [h2]⟩, rfl⟩)
    · have h1 : tierOf l.sender = 1 := by
        have := tier_le w
        have := tier_le u
        rw [huv] at this
        omega
      obtain ⟨a', ha', hn⟩ := hbI.2.2.2 (by rw [huv]; omega)
      refine ⟨a', ha', noAS_mem hn ?_, trivial⟩
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hx', by simp [h1]⟩, rfl⟩)
  have hnoexp : NoExpI b := ⟨a, ha, by rw [← noExpC_eq]; exact hnx, by rw [← noAdvC_eq]; exact hna⟩
  have hbase : BaseI (downOf l.sender) b := by rw [← huv]; exact hbI.1
  have ht := L.deliver _ hx' b hbase hnoten hnoas hnoexp
  obtain ⟨e', hexp, z, himp, hzn⟩ := through_of_triple ht
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pru, hpru, _, _⟩ := bgp_of u
  rw [hsu] at hxs
  have hcu := config_eq u
  rw [huv] at hcu
  have he'mem := exports_mem hxs hpru (links_of w l hl).2.1 hb hact
    (by rw [hcu]; exact hexp)
  have hcw := config_eq w
  have hown := hown'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[w].index).main) z = true := by
    unfold resolvedIn
    rw [hzn, states_idx]
    simp only [Bool.or_eq_true]
    right
    exact hown.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hsu]; exact hxs) e' he'mem z
    (by rw [hcw]; exact himp) hres
  refine ⟨y, hy, ?_⟩
  have hnet := congrArg Prod.fst hyk
  simp only [sourceKey] at hnet
  rw [hnet, (Reasoning.importRoute_network himp).1, (Reasoning.exportRoute_network hexp).1, hbn]

end

end FatTree.Exits.K20.Proof
