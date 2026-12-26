import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Paths
import experiments.fattree.spec.Properties.External

/-!
# The invariant: the routes each router may hold for the prefix

The interfaces are predicates on a route's attributes (`Iface`): a BGP route, not generated,
routing, marked as external, marked as having gone down unless at a core, and carrying the
communities of exactly the tenants `S` among the 8. `KeepsBlockP` with them is kept by every
update (`inv_update`): the links' conditions are the solver's (`table`, `Wan`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree Std.WP LeanBatfish.Smt

attribute [local irreducible] network snapshot

/-- Router `i` is a core. -/
def isCoreB (i : Nat) : Bool := tierOf (configAt snapshot i).hostname == 2

/-- The interface of a router (a core if `core`), for the tenants `S`. -/
def Iface (S : List Nat) (core : Bool) (r : Route) : Prop :=
  Shape (!core) r ∧ ∀ t ∈ tenants, ∃ a, r.bgp = some a ∧ a.communities.contains (cTen t) = decide (t ∈ S)

/-- The interface of router `i`: `Iface`, no `NO_EXPORT`/`NO_ADVERTISE`, and the AS path of a
core's or an aggregation router's route (`Extra`). -/
def Pi (S : List Nat) (i : Nat) (r : Route) : Prop :=
  Iface S (isCoreB i) r ∧ NoMarks r ∧ (isCoreB i = true → PathOk true r) ∧
    (tierOf (configAt snapshot i).hostname = 1 → PathOk false r)

def blk (p : Prefix) : Prefix → Bool := fun q => q == p

/-- What the WAN may announce for the prefix. -/
def Menu (S : List Nat) : Nat → Ip → Route → Prop := fun _ ip x =>
  InOrder S x ∧ ∃ net asPath comms med origin, x = announcement ip net asPath comms med origin

theorem isBgp_of_shape {d : Bool} {r : Route} (h : Shape d r) : r.isBgpRoute = true := by
  obtain ⟨hg, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem tenantTag_eq (t : Nat) : tenantTag t = cTen t := by
  simp only [tenantTag, cTen]

/-- The checks on a router's base routes: none is for an external prefix. -/
theorem base_outside {p : Prefix} (hp : External p) (i : Fin N.size) :
    ∀ y ∈ N.routers[i].base, ¬ InBlock (blk p) y := by
  intro y hy hin
  obtain ⟨q, hq, hc⟩ := (facts i).base y hy
  have : y.network = p := by simpa [InBlock, blk] using hin
  rw [this] at hc
  rw [hp q hq] at hc
  cases hc

theorem senderOf {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    l.sender < N.size := ((facts i).links l hl).1

/-- Every link of the table satisfies its condition (from the solver), but for the deliveries of
categories 12 and 13, which are not used (`Extra`'s are). -/
def TableOk : Prop := ∀ l ∈ table.links, l.label.cat ≠ 12 → l.label.cat ≠ 13 → table.Vc l

/-- Every link of the second table satisfies its condition (from the solver). -/
def TableOk2 : Prop := ∀ l ∈ table2.links, table2.Vc l

theorem mem_table2 {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {lb : Lbl2}
    (hlb : lb ∈ labels2Of l.sender i.val) :
    { sender := l.sender, receiver := i.val, session := l.session, label := lb } ∈ table2.links := by
  simp only [table2, table2Of, allLinks2, List.mem_flatMap, List.mem_map]
  refine ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), l,
    Array.mem_toList_iff.mpr hl, lb, ?_, ?_⟩
  · rw [(facts i).index]; exact hlb
  · rw [(facts i).index]

theorem vc2_of {hvc2 : TableOk2} {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    {lb : Lbl2} (hlb : lb ∈ labels2Of l.sender i.val) (x : Route) (hpre : XPre lb x) :
    Triple (LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x)
      True (XPost lb l.session.remoteIp) (XErr lb) :=
  hvc2 _ (mem_table2 hl hlb) x (fun _ h => by cases h) hpre

theorem mem_table {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {lb : Lbl}
    (hlb : lb ∈ labelsOf l.sender i.val) :
    { sender := l.sender, receiver := i.val, session := l.session, label := lb } ∈ table.links := by
  simp only [table, tableOf, allLinks, List.mem_flatMap, List.mem_map]
  refine ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), l,
    Array.mem_toList_iff.mpr hl, lb, ?_, ?_⟩
  · rw [(facts i).index]; exact hlb
  · rw [(facts i).index]

/-- A link's condition from the table, as a triple about `transfer` on the routers' configurations. -/
theorem vc_of {hvc : TableOk} {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    {lb : Lbl} (hlb : lb ∈ labelsOf l.sender i.val) (hcat : lb.cat ≠ 12 ∧ lb.cat ≠ 13) (x : Route)
    (hpre : KeepPre lb x) :
    Triple (LeanBatfish.Smt.transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x)
      True (KeepPost lb l.session.remoteIp) (KeepErr lb) :=
  hvc _ (mem_table hl hlb) hcat.1 hcat.2 x (fun _ h => by cases h) hpre

theorem holds_of_triple {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) : Holds x Q E := by
  have := (Triple.iff.mp ht) trivial
  cases x <;> exact this

/-- A core's import of what its WAN peer announces, from the residual programs of `Wan`. -/
theorem wan_holds {i : Nat} {s : Bgp.Session} (hs : wanOk i s = true) {x : Route} {attrs : BgpAttrs}
    (hb : x.bgp = some attrs) {nhip : Ip} (hnh : x.nextHopIp? = some nhip)
    {Q : Option Route → Prop} {E : String → Prop}
    (hQn : Bgp.AsPath.containsAs attrs.asPath (ImportInfo.of s).localAs = true → Q none)
    (ht : ∀ t ∈ wanTrees, t.vcAcc x (importBase (ImportInfo.of s) x attrs nhip) (fun o => Q (some o))
      (Q none) E) :
    Holds (Bgp.importRoute (configAt snapshot i) s x) Q E := by
  apply import_sound none (configAt snapshot i) (configAt snapshot i) s x Q E (fun _ h => by cases h)
  simp only [wanOk, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hs
  obtain ⟨hmem, _⟩ := hs
  obtain ⟨t, ht', heq⟩ := List.mem_map.mp hmem
  unfold LinkRes.vcImport
  rw [hb]
  simp only []
  split
  · exact hQn ‹_›
  · rw [hnh]
    simp only []
    rw [← heq]
    exact ht t ht'

theorem cDown_eq : downTag = cDown := rfl
theorem cExt_eq : externalTag = cExt := rfl

theorem core_of_ext {i : Fin N.size} {e : Ip × Bgp.Session} (he : e ∈ N.routers[i].externalPeers) :
    tierOf (configAt snapshot i.val).hostname = 2 := by
  by_cases hc : tierOf (configAt snapshot i.val).hostname = 2
  · exact hc
  · rw [(facts i).ext.2 hc] at he
    simp at he

theorem wanOk_of {i : Fin N.size} {e : Ip × Bgp.Session} (he : e ∈ N.routers[i].externalPeers) :
    wanOk i.val e.2 = true :=
  ((facts i).ext.1 (core_of_ext he)).1 e he

theorem tenants_of_order {S : List Nat} {x : Route} (h : ForTenants S x) :
    ∀ t ∈ tenants, (communitiesOf x).contains (cTen t) = decide (t ∈ S) := by
  intro t ht
  have h1 : 1 ≤ t ∧ t ≤ 8 := by simp [tenants] at ht; omega
  have := h t h1.1 h1.2
  rw [tenantTag_eq] at this
  cases hc : (communitiesOf x).contains (cTen t) <;> simp_all

/-- What a core keeps of the WAN's announcements fits its interface. -/
theorem wan_keep {p : Prefix} (S : List Nat) (i : Fin N.size) (ip : Ip) (s : Bgp.Session)
    (he : (ip, s) ∈ N.routers[i].externalPeers) (x : Route) (hx : Menu S i.val ip x) :
    FitsOptP (blk p) (Pi S i.val) (Bgp.importRoute N.routers[i].config s x) := by
  have hc := core_of_ext he
  have hs := wanOk_of he
  obtain ⟨hord, net, asPath, comms, med, origin, rfl⟩ := hx
  intro y hy _
  rw [(facts i).config] at hy
  have ht := tenants_of_order hord.1
  have hd := hord.2.1
  have hx := hord.2.2.1
  have hne := hord.2.2.2.1
  have hna := hord.2.2.2.2.1
  have has := hord.2.2.2.2.2
  simp only [communitiesOf, announcement, Option.map_some, Option.getD_some, cDown_eq, cExt_eq,
    Route.asPath] at ht hd hx hne hna has
  have hh := wan_holds (i := i.val) hs (x := announcement ip net asPath comms med origin) rfl rfl
    (Q := WanKeepQ _) (E := fun _ => True) (fun _ z hz => by cases hz)
    (fun t ht => by
      simp only [wanTrees, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact wanKeep1 _ _ _ _ rfl rfl rfl hd hx
      · exact wanKeep2 _ _ _ _ rfl rfl rfl hd hx
      · exact wanKeep3 _ _ _ _ rfl rfl rfl hd hx)
  rw [hy] at hh
  obtain ⟨hshape, hten, a, ha, hane, hana, hapath⟩ := hh y rfl
  have hcore : isCoreB i.val = true := by simp [isCoreB, hc]
  refine ⟨⟨by rw [hcore]; exact hshape, fun t htm => ?_⟩, ⟨a, ha, hane.trans hne, hana.trans hna⟩,
    fun _ => ⟨a, ha, ?_⟩, fun h1 => by rw [hc] at h1; cases h1⟩
  · obtain ⟨a, ha, hat⟩ := hten t htm
    exact ⟨a, ha, hat.trans (ht t htm)⟩
  · simp only [↓reduceIte]
    rw [hapath]
    exact render_lCore has

/-- A core imports the WAN's announcement of an external prefix for some of the tenants. -/
theorem wan_deliv {p : Prefix} (hp : External p) {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (i : Fin N.size) (ip : Ip) (s : Bgp.Session)
    (he : (ip, s) ∈ N.routers[i].externalPeers) (x : Route) (hx : Menu S i.val ip x)
    (hnet : x.network = p) :
    ∃ z, Bgp.importRoute N.routers[i].config s x = .ok (some z) ∧ z.nextHop = .ip ip := by
  have hs := wanOk_of he
  have hloc : 4200000000 ≤ (ImportInfo.of s).localAs := by
    simp only [wanOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2
  obtain ⟨hord, net, asPath, comms, med, origin, rfl⟩ := hx
  rw [(facts i).config]
  have ht := tenants_of_order hord.1
  have hd := hord.2.1
  have hx := hord.2.2.1
  have has := hord.2.2.2.2.2
  simp only [communitiesOf, announcement, Option.map_some, Option.getD_some, cDown_eq, cExt_eq,
    Route.asPath] at ht hd hx has
  have hsome : SomeTenant comms := by
    obtain ⟨t, htS⟩ := List.exists_mem_of_ne_nil S hne
    have h18 := hS t htS
    have htm : t ∈ tenants := by simp [tenants]; omega
    refine ⟨t, htm, ?_⟩
    rw [ht t htm]; simpa using htS
  have hfab : wanFabric.permits (announcement ip net asPath comms med origin).network = false := by
    simp only [announcement] at hnet ⊢; rw [hnet]; exact fabric_permits hp
  have hh := wan_holds (i := i.val) hs (x := announcement ip net asPath comms med origin) rfl rfl
    (Q := WanDelivQ ip) (E := fun _ => False)
    (fun hc => by
      exfalso
      simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true', Array.contains_iff_mem] at hc
      obtain ⟨seg, hseg, hmem⟩ := hc
      exact absurd hloc (Nat.not_le.mpr (has seg hseg _ hmem)))
    (fun t ht => by
      simp only [wanTrees, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact wanDeliv1 _ _ _ _ rfl hfab hd hx hsome
      · exact wanDeliv2 _ _ _ _ rfl hfab hd hx hsome
      · exact wanDeliv3 _ _ _ _ rfl hfab hd hx hsome)
  revert hh
  cases Bgp.importRoute (configAt snapshot i.val) s (announcement ip net asPath comms med origin) with
  | ok o =>
    intro hh
    obtain ⟨z, rfl, hz⟩ := hh
    exact ⟨z, rfl, hz⟩
  | error m => intro hh; exact hh.elim

end FatTree.Exits.K40.Sol
