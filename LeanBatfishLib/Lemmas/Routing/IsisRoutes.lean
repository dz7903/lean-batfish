import LeanBatfishLib.Lemmas.Routing.BestRoutes
import LeanBatfishLib.Lemmas.Model.Blocks
import LeanBatfishLib.Lemmas.Policy.Frames

/-!
# IS-IS routes spread one adjacency at a time

A route an IS-IS process sends at level 2 reaches each adjacent process when it updates. An
*internal* route (level 1 or level 2, not redistributed) for prefix `L` sent over a level-2
adjacency gives the receiver an internal route for `L` that it sends on in turn
(`isisStep_spread`), and an IS-IS route for `L` offered to its main RIB.

Two facts about the tables make this work, and hold when the router's policies never set the
administrative distance (Juniper's distances: 15 and 18 for internal routes, 160 and 165 for
external ones):

* only redistributed routes are marked `nonRouting`, and their distance is that of external
  routes, worse than any internal route's (`isisOwn_admin`);
* the attached default route is the only route with the `isisAttach` mark
  (`AttachDefault`, kept by every update, `isisStep_attach`).

`isisRouterOkB` and `adminOrderB` check these conditions on a router by computation.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-! ## Generic facts -/

/-- Collecting keeps everything each element produces. -/
theorem collect_mem {α β : Type} {xs : List α} {f : α → EvalM (Array β)} {ys : Array β}
    (h : Router.collect xs f = .ok ys) {x : α} (hx : x ∈ xs) {zs : Array β} (hz : f x = .ok zs)
    {y : β} (hy : y ∈ zs) : y ∈ ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    simp only [Router.collect, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i za hza
      split at h
      · cases h
      · rename_i ws hw
        cases h
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hz] at hza; cases hza; exact Array.mem_append_left _ hy
        · exact Array.mem_append_right _ (ih hw hx)

/-- The default route, the network of the attached default route. -/
def defaultPrefix : Prefix := ⟨⟨0⟩, 0⟩

/-- An internal IS-IS route: level 1 or level 2, not redistributed. -/
abbrev Internal (r : Route) : Prop := r.protocol = .isisL1 ∨ r.protocol = .isisL2

/-- Only the attached default route has the `isisAttach` mark. -/
def AttachDefault (rs : Array Route) : Prop := ∀ e ∈ rs, e.isisAttach = true → e.network = defaultPrefix

/-! ## What a router receives -/

theorem isisReceived_mem {net : Array Router} {r : Router} {X : Nat → RouterState}
    {level : IsisLevel} {admin : RoutingProtocol → Nat} {rec : Array Route}
    (h : r.isisReceived net X level admin = .ok rec) {l : IsisLink} (hl : l ∈ r.isisLinks)
    (hlev : l.adj.level = level) {k : Router} (hk : net[l.sender]? = some k) {kp : IsisProcess}
    (hkp : k.isis = some kp) {ka : RoutingProtocol → Nat} (hka : Isis.admins k.config = .ok ka)
    {y : Route} (hy : y ∈ Isis.sent ka kp level (X l.sender).isisL1 (X l.sender).isisL2) :
    Isis.receive admin l.adj y ∈ rec := by
  unfold Router.isisReceived at h
  refine collect_mem h (Array.mem_toList_iff.mpr hl) ?_ (Array.mem_map_of_mem hy)
  simp [hlev, hk, hkp, hka, bind, Except.bind, pure, Except.pure]

theorem isisReceived_routes {net : Array Router} {r : Router} {X : Nat → RouterState}
    {level : IsisLevel} {admin : RoutingProtocol → Nat} {rec : Array Route}
    (h : r.isisReceived net X level admin = .ok rec) {z : Route} (hz : z ∈ rec) :
    ∃ l ∈ r.isisLinks, ∃ y, z = Isis.receive admin l.adj y ∧
      ∃ k kp ka, net[l.sender]? = some k ∧ k.isis = some kp ∧ Isis.admins k.config = .ok ka ∧
        y ∈ Isis.sent ka kp level (X l.sender).isisL1 (X l.sender).isisL2 := by
  unfold Router.isisReceived at h
  obtain ⟨l, hl, zs, hzs, hz⟩ := mem_collect h hz
  refine ⟨l, Array.mem_toList_iff.mp hl, ?_⟩
  by_cases hlev : l.adj.level ≠ level
  · simp [hlev, pure, Except.pure] at hzs; subst hzs; simp at hz
  simp only [ne_eq, Classical.not_not] at hlev
  cases hk : net[l.sender]? with
  | none => simp [hlev, hk, throw, throwThe, MonadExceptOf.throw] at hzs
  | some k =>
    cases hkp : k.isis with
    | none => simp [hlev, hk, hkp, pure, Except.pure] at hzs; subst hzs; simp at hz
    | some kp =>
      cases hka : Isis.admins k.config with
      | error e => simp [hlev, hk, hkp, hka, bind, Except.bind] at hzs
      | ok ka =>
        simp [hlev, hk, hkp, hka, bind, Except.bind, pure, Except.pure] at hzs
        subst hzs
        obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp hz
        exact ⟨y, rfl, k, kp, ka, rfl, hkp, hka, hy⟩

/-! ## What a router redistributes -/

theorem isisRedistribute_admin {c : Configuration} {p : IsisProcess} {pol : RoutingPolicy}
    {x e : Route} (h : Isis.redistribute c p pol x = .ok (some e)) (hc : c.keepsAdmin = true)
    (hpol : ∀ st ∈ pol.statements, st.keepsAdmin = true) :
    ∃ a, Isis.adminCost c (if p.level1 then .isisEl1 else .isisEl2) = .ok a ∧ e.admin = a ∧
      e.isisAttach = false ∧ e.protocol = (if p.level1 then .isisEl1 else .isisEl2) := by
  unfold Isis.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨a, ha, process_admin ho hc hpol, process_isisAttach ho, process_protocol ho⟩
    · cases h

theorem admins_ok {c : Configuration} {admin : RoutingProtocol → Nat}
    (h : Isis.admins c = .ok admin) :
    Isis.adminCost c .isisL1 = .ok (admin .isisL1) ∧ Isis.adminCost c .isisL2 = .ok (admin .isisL2) ∧
      Isis.adminCost c .isisEl1 = .ok (admin .isisEl1) ∧
      Isis.adminCost c .isisEl2 = .ok (admin .isisEl2) := by
  unfold Isis.admins at h
  obtain ⟨l1, h1, h⟩ := bind_ok h
  obtain ⟨l2, h2, h⟩ := bind_ok h
  obtain ⟨e1, h3, h⟩ := bind_ok h
  obtain ⟨e2, h4, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨h1, h2, h3, h4⟩

/-- The routes a router redistributes into IS-IS are external routes of the level the process
redistributes at, with their distance, and no `isisAttach` mark. -/
theorem isisOwn_admin {r : Router} {p : IsisProcess} {old : RouterState} {ext : Array Route}
    (h : r.isisOwn p old = .ok ext) (hc : r.config.keepsAdmin = true)
    (hpol : ∀ pol, r.isisExport = some pol → ∀ st ∈ pol.statements, st.keepsAdmin = true)
    {admin : RoutingProtocol → Nat} (hadm : Isis.admins r.config = .ok admin) :
    ∀ e ∈ ext, e.protocol = (if p.level1 then .isisEl1 else .isisEl2) ∧
      e.admin = admin e.protocol ∧ e.isisAttach = false := by
  intro e he
  unfold Router.isisOwn at h
  split at h
  · simp [pure, Except.pure] at h; subst h; simp at he
  · rename_i pol hp
    obtain ⟨x, _, zs, hzs, he⟩ := mem_collect h he
    obtain ⟨o, ho, hzs⟩ := bind_ok hzs
    simp only [pure, Except.pure, Except.ok.injEq] at hzs
    subst hzs
    cases o with
    | none => simp at he
    | some e' =>
      simp only [Option.toArray_some, Array.mem_singleton] at he
      subst he
      obtain ⟨a, ha, hadm', hatt, hpr⟩ := isisRedistribute_admin ho hc (hpol pol hp)
      obtain ⟨_, _, h3, h4⟩ := admins_ok hadm
      refine ⟨hpr, ?_, hatt⟩
      rw [hpr]
      split at ha
      · rw [h3] at ha; cases ha; simp [*]
      · rw [h4] at ha; cases ha; simp [*]

/-! ## The routes offered to the main RIB -/

/-- The order `Isis.mainRibRoutes` ranks routes by. -/
def rankLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

/-- A list has an element ranked first. -/
theorem exists_rank_least (f : Route → Nat × Nat × Nat) :
    ∀ (l : List Route), l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, rankLe (f m) (f y) = true := by
  intro l hl
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    by_cases has : as = []
    · subst has
      refine ⟨a, by simp, fun y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      simp [rankLe]
    · obtain ⟨m, hm, hmin⟩ := ih has
      by_cases hlt : rankLe (f a) (f m) = true
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [rankLe]
        · have h1 := hmin y hy
          generalize f a = ka at hlt h1 ⊢
          generalize f m = km at hlt h1 ⊢
          generalize f y = ky at hlt h1 ⊢
          obtain ⟨a1, a2, a3⟩ := ka; obtain ⟨b1, b2, b3⟩ := km; obtain ⟨c1, c2, c3⟩ := ky
          simp only [rankLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
          omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · generalize f y = ky at hlt ⊢
          generalize f m = km at hlt ⊢
          obtain ⟨a1, a2, a3⟩ := ky; obtain ⟨b1, b2, b3⟩ := km
          simp only [rankLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
          omega
        · exact hmin y hy

/-- The IS-IS routes offered to the main RIB include one for the prefix of every route of the
tables without the attached-default mark, when the routes marked `nonRouting` for that prefix
have a worse distance. -/
theorem mainRibRoutes_has {p : IsisProcess} {l1 l2 : Array Route} {z : Route}
    (hz : z ∈ l1 ++ l2) (hza : z.isisAttach = false)
    (hnr : ∀ x ∈ l1 ++ l2, x.network = z.network → x.nonRouting = true → z.admin < x.admin) :
    ∃ y ∈ Isis.mainRibRoutes p l1 l2, y.network = z.network := by
  let rank (r : Route) : Nat × Nat × Nat :=
    (r.admin, if r.protocol == .isisL1 || r.protocol == .isisEl1 then 1 else 2, r.metric)
  let cands := (l1 ++ l2).filter fun r => !(r.isisAttach && p.level2)
  have hzc : z ∈ cands := Array.mem_filter.mpr ⟨hz, by simp [hza]⟩
  have hne : cands.toList.filter (·.network == z.network) ≠ [] := by
    intro he
    have : z ∈ cands.toList.filter (·.network == z.network) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hzc, by simp⟩
    rw [he] at this; cases this
  obtain ⟨m, hm, hmin⟩ := exists_rank_least rank _ hne
  obtain ⟨hmc, hmn⟩ := List.mem_filter.mp hm
  have hmc := Array.mem_toList_iff.mp hmc
  have hmn : m.network = z.network := by simpa using hmn
  have hml : m ∈ l1 ++ l2 := (Array.mem_filter.mp hmc).1
  have hmz := hmin z (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hzc, by simp⟩)
  have hmr : m.nonRouting = false := by
    cases hnrm : m.nonRouting
    · rfl
    · have := hnr m hml hmn hnrm
      simp only [rankLe, rank, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at hmz
      omega
  refine ⟨m, ?_, hmn⟩
  unfold Isis.mainRibRoutes
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hmc, ?_⟩, by simp [hmr]⟩
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq]
  intro x hx
  by_cases hxn : x.network = m.network
  · right
    have h := hmin x (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hx, by simp [hxn, hmn]⟩)
    simpa [rankLe, rank] using h
  · exact Or.inl hxn

/-! ## An update of the IS-IS tables -/

/-- The protocols of the routes of a level's table. -/
def LevelProto : IsisLevel → RoutingProtocol → Prop
  | .level1, q => q = .isisL1 ∨ q = .isisEl1
  | .level2, q => q = .isisL2 ∨ q = .isisEl2

/-- A route of a level's table of a router whose IS-IS distances are `admin`: of a protocol of
the level, with its distance; only external routes are marked `nonRouting`, and only the
attached default route `isisAttach`. -/
structure Row (admin : RoutingProtocol → Nat) (level : IsisLevel) (u : Route) : Prop where
  proto : LevelProto level u.protocol
  admin : u.admin = admin u.protocol
  nonRouting : u.nonRouting = true → u.protocol = .isisEl1 ∨ u.protocol = .isisEl2
  attach : u.isisAttach = true → u.network = defaultPrefix

/-- The IS-IS tables of a router state: each holds routes of its level, and only the attached
default route has the `isisAttach` mark. -/
def IsisGood (x : RouterState) : Prop :=
  (∀ u ∈ x.isisL1, LevelProto .level1 u.protocol ∧ (u.isisAttach = true → u.network = defaultPrefix)) ∧
  (∀ u ∈ x.isisL2, LevelProto .level2 u.protocol ∧ (u.isisAttach = true → u.network = defaultPrefix))

theorem isisGood_empty : IsisGood {} := by simp [IsisGood]

/-- What a router with good tables sends at level 2. -/
theorem sent_level2 {ka : RoutingProtocol → Nat} {kp : IsisProcess} {x : RouterState}
    (hx : IsisGood x) {y : Route} (hy : y ∈ Isis.sent ka kp .level2 x.isisL1 x.isisL2) :
    LevelProto .level2 y.protocol ∧ (y.isisAttach = true → y.network = defaultPrefix) := by
  simp only [Isis.sent] at hy
  split at hy
  · rcases Array.mem_append.mp hy with hy | hy
    · exact hx.2 y hy
    · obtain ⟨u, hu, rfl⟩ := Array.mem_map.mp hy
      obtain ⟨hu, hatt⟩ := Array.mem_filter.mp hu
      refine ⟨?_, fun h => absurd h (by simpa [Isis.upgrade] using hatt)⟩
      simp only [Isis.upgrade, LevelProto]
      split <;> simp
  · exact hx.2 y hy

/-- What a router with good tables sends at level 1. -/
theorem sent_level1 {ka : RoutingProtocol → Nat} {kp : IsisProcess} {x : RouterState}
    (hx : IsisGood x) {y : Route} (hy : y ∈ Isis.sent ka kp .level1 x.isisL1 x.isisL2) :
    LevelProto .level1 y.protocol ∧ (y.isisAttach = true → y.network = defaultPrefix) :=
  hx.1 y hy

/-- The routes a router receives from neighbors with good tables are rows of the level. -/
theorem isisReceived_rows {net : Array Router} {r : Router} {X : Nat → RouterState}
    {level : IsisLevel} {admin : RoutingProtocol → Nat} {rec : Array Route}
    (h : r.isisReceived net X level admin = .ok rec)
    (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender)) : ∀ z ∈ rec, Row admin level z ∧ z.nonRouting = false := by
  intro z hz
  obtain ⟨l, hl, y, rfl, k, kp, ka, _, _, _, hy⟩ := isisReceived_routes h hz
  have hy' : LevelProto level y.protocol ∧ (y.isisAttach = true → y.network = defaultPrefix) := by
    cases level
    · exact sent_level1 (hnb l hl) hy
    · exact sent_level2 (hnb l hl) hy
  exact ⟨⟨hy'.1, rfl, by simp [Isis.receive], hy'.2⟩, rfl⟩

/-- What an update of the IS-IS tables is made of. -/
theorem isisStep_parts {net : Array Router} {r : Router} {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route} (h : r.isisStep net X old = .ok res)
    {p : IsisProcess} (hp : r.isis = some p) :
    ∃ admin ext rec1 rec2, Isis.admins r.config = .ok admin ∧ r.isisOwn p old = .ok ext ∧
      r.isisReceived net X .level1 admin = .ok rec1 ∧ r.isisReceived net X .level2 admin = .ok rec2 ∧
      res.1 = Isis.best (r.isisLocal1 ++ (if p.level1 then ext else #[]) ++ rec1) ∧
      res.2.1 = Isis.level2Table admin p (r.isisLocal2 ++ (if p.level1 then #[] else ext)) rec2 res.1 ∧
      res.2.2 = Isis.mainRibRoutes p res.1 res.2.1 := by
  unfold Router.isisStep at h
  simp only [hp] at h
  obtain ⟨admin, ha, h⟩ := bind_ok h
  obtain ⟨ext, hext, h⟩ := bind_ok h
  obtain ⟨rec1, hrec1, h⟩ := bind_ok h
  obtain ⟨rec2, hrec2, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨admin, ext, rec1, rec2, ha, hext, hrec1, hrec2, rfl, rfl, rfl⟩

/-- The facts about a router's IS-IS configuration the lemmas below need: its policies keep
administrative distances, and the routes it originates at each level are rows of the level,
not marked `nonRouting`. -/
structure IsisRouterOk (r : Router) (admin : RoutingProtocol → Nat) : Prop where
  keepsAdmin : r.config.keepsAdmin = true
  exportKeeps : ∀ pol, r.isisExport = some pol → ∀ st ∈ pol.statements, st.keepsAdmin = true
  local1 : ∀ u ∈ r.isisLocal1, Row admin .level1 u ∧ u.nonRouting = false
  local2 : ∀ u ∈ r.isisLocal2, Row admin .level2 u ∧ u.nonRouting = false

/-- `LevelProto`, by computation. -/
def levelProtoB : IsisLevel → RoutingProtocol → Bool
  | .level1, q => q == .isisL1 || q == .isisEl1
  | .level2, q => q == .isisL2 || q == .isisEl2

/-- `Row`, by computation, for a route not marked `nonRouting`. -/
def rowB (admin : RoutingProtocol → Nat) (level : IsisLevel) (u : Route) : Bool :=
  levelProtoB level u.protocol && u.admin == admin u.protocol && !u.nonRouting &&
    (!u.isisAttach || u.network == defaultPrefix)

/-- `IsisRouterOk`, by computation. -/
def isisRouterOkB (r : Router) (admin : RoutingProtocol → Nat) : Bool :=
  r.config.keepsAdmin &&
  (match r.isisExport with
    | some pol => pol.statements.all (·.keepsAdmin)
    | none => true) &&
  r.isisLocal1.all (rowB admin .level1) && r.isisLocal2.all (rowB admin .level2)

theorem row_of_rowB {admin : RoutingProtocol → Nat} {level : IsisLevel} {u : Route}
    (h : rowB admin level u = true) : Row admin level u ∧ u.nonRouting = false := by
  simp only [rowB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨hp, ha⟩, hnr⟩, hatt⟩ := h
  refine ⟨⟨?_, ha, fun h => (by rw [hnr] at h; cases h), fun h => ?_⟩, hnr⟩
  · cases level <;> simpa [levelProtoB, LevelProto] using hp
  · rcases hatt with h' | h'
    · rw [h] at h'; cases h'
    · exact h'

theorem IsisRouterOk.of_check {r : Router} {admin : RoutingProtocol → Nat}
    (h : isisRouterOkB r admin = true) : IsisRouterOk r admin := by
  simp only [isisRouterOkB, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨hk, he⟩, h1⟩, h2⟩ := h
  refine ⟨hk, fun pol hpol st hst => ?_, fun u hu => row_of_rowB (h1 u hu),
    fun u hu => row_of_rowB (h2 u hu)⟩
  rw [hpol] at he
  simp only [Array.all_eq_true'] at he
  exact he st hst


/-- The tables an update builds are made of rows of their level. -/
theorem isisStep_rows {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res) {p : IsisProcess} (hp : r.isis = some p)
    {admin : RoutingProtocol → Nat} (hadm : Isis.admins r.config = .ok admin)
    (hr : IsisRouterOk r admin) (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender)) :
    (∀ u ∈ res.1, Row admin .level1 u) ∧ (∀ u ∈ res.2.1, Row admin .level2 u) := by
  obtain ⟨admin', ext, rec1, rec2, ha, hext, hrec1, hrec2, h1, h2, _⟩ := isisStep_parts h hp
  rw [hadm] at ha; cases ha
  have he := isisOwn_admin hext hr.keepsAdmin hr.exportKeeps hadm
  have hext1 : ∀ u ∈ (if p.level1 then ext else #[]), Row admin .level1 u := by
    intro u hu
    split at hu
    · rename_i hl
      obtain ⟨hpr, had, hatt⟩ := he u hu
      simp only [hl, ↓reduceIte] at hpr
      exact ⟨by simp [LevelProto, hpr], had, fun _ => by simp [hpr], by simp [hatt]⟩
    · simp at hu
  have hext2 : ∀ u ∈ (if p.level1 then #[] else ext), Row admin .level2 u := by
    intro u hu
    split at hu
    · simp at hu
    · rename_i hl
      obtain ⟨hpr, had, hatt⟩ := he u hu
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at hpr
      exact ⟨by simp [LevelProto, hpr], had, fun _ => by simp [hpr], by simp [hatt]⟩
  have hr1 := isisReceived_rows hrec1 hnb
  have hr2 := isisReceived_rows hrec2 hnb
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [h1] at hu
    rcases Array.mem_append.mp (mem_bestBy hu) with hu | hu
    · rcases Array.mem_append.mp hu with hu | hu
      · exact (hr.local1 u hu).1
      · exact hext1 u hu
    · exact (hr1 u hu).1
  · rw [h2] at hu
    unfold Isis.level2Table at hu
    have hsub : u ∈ r.isisLocal2 ++ (if p.level1 then #[] else ext) ++ rec2 := by
      split at hu
      · rcases Array.mem_append.mp (mem_bestBy hu) with hu | hu
        · exact Array.mem_append_left _ hu
        · exact Array.mem_append_right _ (Array.mem_filter.mp hu).1
      · exact mem_bestBy hu
    rcases Array.mem_append.mp hsub with hu | hu
    · rcases Array.mem_append.mp hu with hu | hu
      · exact (hr.local2 u hu).1
      · exact hext2 u hu
    · exact (hr2 u hu).1

/-- An update keeps the IS-IS tables good. -/
theorem isisStep_good {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res) {admin : RoutingProtocol → Nat}
    (hadm : Isis.admins r.config = .ok admin) (hr : IsisRouterOk r admin)
    (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender)) :
    IsisGood { isisL1 := res.1, isisL2 := res.2.1 } := by
  cases hp : r.isis with
  | none =>
    unfold Router.isisStep at h
    simp [hp, pure, Except.pure] at h
    subst h
    simp [IsisGood]
  | some p =>
    obtain ⟨h1, h2⟩ := isisStep_rows h hp hadm hr hnb
    exact ⟨fun u hu => ⟨(h1 u hu).proto, (h1 u hu).attach⟩,
      fun u hu => ⟨(h2 u hu).proto, (h2 u hu).attach⟩⟩

/-! ## Spreading -/

/-- IS-IS distances ordered as Juniper's: level 1 before level 2, both before external
routes. -/
structure AdminOrder (admin : RoutingProtocol → Nat) : Prop where
  l1_le : admin .isisL1 ≤ admin .isisL2
  el1 : admin .isisL2 < admin .isisEl1
  el2 : admin .isisL2 < admin .isisEl2

/-- `AdminOrder`, by computation. -/
def adminOrderB (admin : RoutingProtocol → Nat) : Bool :=
  decide (admin .isisL1 ≤ admin .isisL2) && decide (admin .isisL2 < admin .isisEl1) &&
    decide (admin .isisL2 < admin .isisEl2)

theorem AdminOrder.of_check {admin : RoutingProtocol → Nat} (h : adminOrderB admin = true) :
    AdminOrder admin := by
  simp only [adminOrderB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem morePreferred_le {a b : Nat × Nat} (h : Rib.morePreferred a b = false) : b.1 ≤ a.1 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Rib.morePreferred, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp,
    beq_iff_eq] at h
  omega

/-- **IS-IS spreads one adjacency at a time.** If a neighbor across a level-2 adjacency sends
an internal route for `L`, the router, after it updates, sends an internal route for `L` at
level 2 in turn, and offers an IS-IS route for `L` to its main RIB. -/
theorem isisStep_spread {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res) {p : IsisProcess} (hp : r.isis = some p)
    {admin : RoutingProtocol → Nat} (hadm : Isis.admins r.config = .ok admin)
    (hord : AdminOrder admin) (hr : IsisRouterOk r admin)
    (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender)) {L : Prefix} (hL : L ≠ defaultPrefix)
    {l : IsisLink} (hl : l ∈ r.isisLinks) (hlev : l.adj.level = .level2) {k : Router}
    (hk : net[l.sender]? = some k) {kp : IsisProcess} (hkp : k.isis = some kp)
    {ka : RoutingProtocol → Nat} (hka : Isis.admins k.config = .ok ka) {y : Route}
    (hy : y ∈ Isis.sent ka kp .level2 (X l.sender).isisL1 (X l.sender).isisL2)
    (hyL : y.network = L) (hyi : Internal y) :
    (∃ w ∈ Isis.sent admin p .level2 res.1 res.2.1, w.network = L ∧ Internal w) ∧
      ∃ w ∈ res.2.2, w.network = L := by
  obtain ⟨admin', ext, rec1, rec2, ha, _, _, hrec2, _, h2, h3⟩ := isisStep_parts h hp
  rw [hadm] at ha; cases ha
  obtain ⟨rows1, rows2⟩ := isisStep_rows h hp hadm hr hnb
  have hz := isisReceived_mem hrec2 hl hlev hk hkp hka hy
  have hyp : y.protocol = .isisL2 := by
    rcases (sent_level2 (hnb l hl) hy).1 with h | h <;> rcases hyi with h' | h' <;> simp_all
  generalize hzdef : Isis.receive admin l.adj y = z at hz
  have hzn : z.network = L := by rw [← hzdef]; exact hyL
  have hza : z.admin = admin .isisL2 := by rw [← hzdef]; simp [Isis.receive, hyp]
  -- A route for `L` in the tables, at most as far as an internal level-2 route.
  have claim : ∃ w, w.network = L ∧ w.admin ≤ admin .isisL2 ∧
      (w ∈ res.2.1 ∨ (w ∈ res.1 ∧ (p.level1 && p.level2) = true ∧ w.protocol = .isisL1)) := by
    rw [h2]
    unfold Isis.level2Table
    split
    · rename_i hb
      obtain ⟨m, hm, hmn, hmz⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
        (Array.mem_append_left
          ((res.1.filter (!·.isisAttach)).map (Isis.upgrade admin)) hz)
      have hmz := morePreferred_le hmz
      simp only at hmz
      rcases Array.mem_append.mp (mem_bestBy hm) with hm' | hm'
      · obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
          (Array.mem_append_right (r.isisLocal2 ++ (if p.level1 then #[] else ext))
            (Array.mem_filter.mpr ⟨hm', Array.contains_iff_mem.mpr hm⟩))
        have hwm := morePreferred_le hwm
        simp only at hwm
        exact ⟨w, by rw [hwn, hmn, hzn], by omega, Or.inl hw⟩
      · obtain ⟨u, hu, rfl⟩ := Array.mem_map.mp hm'
        obtain ⟨hu, _⟩ := Array.mem_filter.mp hu
        have hrow := rows1 u hu
        have hup : u.protocol ≠ .isisEl1 := by
          intro he
          have : (Isis.upgrade admin u).admin = admin .isisEl2 := by simp [Isis.upgrade, he]
          have := hord.el2
          omega
        have hu1 : u.protocol = .isisL1 := by
          rcases hrow.proto with h | h
          · exact h
          · exact absurd h hup
        refine ⟨u, by rw [← hzn, ← hmn]; simp [Isis.upgrade], ?_, Or.inr ⟨hu, hb, hu1⟩⟩
        rw [hrow.admin, hu1]
        exact hord.l1_le
    · obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
        (Array.mem_append_right (r.isisLocal2 ++ (if p.level1 then #[] else ext)) hz)
      have hwm := morePreferred_le hwm
      simp only at hwm
      exact ⟨w, by rw [hwn, hzn], by omega, Or.inl hw⟩
  obtain ⟨w, hwn, hwa, hw⟩ := claim
  have hwatt : w.isisAttach = false := by
    cases hatt : w.isisAttach
    · rfl
    · exfalso; apply hL; rw [← hwn]
      rcases hw with hw | ⟨hw, _, _⟩
      · exact (rows2 w hw).attach hatt
      · exact (rows1 w hw).attach hatt
  have hwl : w ∈ res.1 ++ res.2.1 := by
    rcases hw with hw | ⟨hw, _⟩
    · exact Array.mem_append_right _ hw
    · exact Array.mem_append_left _ hw
  refine ⟨?_, ?_⟩
  · rcases hw with hw | ⟨hw, hb, hw1⟩
    · have hrow := rows2 w hw
      have hw2 : w.protocol = .isisL2 := by
        rcases hrow.proto with h | h
        · exact h
        · have := hrow.admin; rw [h] at this; have := hord.el2; omega
      refine ⟨w, ?_, hwn, Or.inr hw2⟩
      simp only [Isis.sent]
      split
      · exact Array.mem_append_left _ hw
      · exact hw
    · refine ⟨Isis.upgrade admin w, ?_, by simp [Isis.upgrade, hwn],
        Or.inr (by simp [Isis.upgrade, hw1])⟩
      simp only [Isis.sent, hb, ↓reduceIte]
      exact Array.mem_append_right _
        (Array.mem_map_of_mem (Array.mem_filter.mpr ⟨hw, by simp [hwatt]⟩))
  · rw [h3]
    have hnr : ∀ x ∈ res.1 ++ res.2.1, x.network = w.network → x.nonRouting = true →
        w.admin < x.admin := by
      intro x hx _ hxr
      have key : x.admin = admin x.protocol ∧
          (x.protocol = .isisEl1 ∨ x.protocol = .isisEl2) := by
        rcases Array.mem_append.mp hx with hx | hx
        · exact ⟨(rows1 x hx).admin, (rows1 x hx).nonRouting hxr⟩
        · exact ⟨(rows2 x hx).admin, (rows2 x hx).nonRouting hxr⟩
      obtain ⟨hxa, hxp⟩ := key
      have := hord.el1
      have := hord.el2
      rcases hxp with hxp | hxp <;> rw [hxa, hxp] <;> omega
    obtain ⟨y', hy', hy'n⟩ := mainRibRoutes_has (p := p) hwl hwatt hnr
    exact ⟨y', hy', hy'n.trans hwn⟩

/-- A router sends at level 2 an internal route for each network of the internal level-2 routes
it originates. -/
theorem isisStep_origin {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res) {p : IsisProcess} (hp : r.isis = some p)
    {admin : RoutingProtocol → Nat} (hadm : Isis.admins r.config = .ok admin)
    (hord : AdminOrder admin) (hr : IsisRouterOk r admin)
    (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender)) {u : Route} (hu : u ∈ r.isisLocal2)
    (hup : u.protocol = .isisL2) :
    ∃ w ∈ Isis.sent admin p .level2 res.1 res.2.1, w.network = u.network ∧ Internal w := by
  obtain ⟨admin', ext, rec1, rec2, ha, _, _, _, _, h2, _⟩ := isisStep_parts h hp
  rw [hadm] at ha; cases ha
  obtain ⟨_, rows2⟩ := isisStep_rows h hp hadm hr hnb
  have hua : u.admin = admin .isisL2 := by rw [(hr.local2 u hu).1.admin, hup]
  have : ∃ w ∈ res.2.1, w.network = u.network ∧ w.admin ≤ admin .isisL2 := by
    rw [h2]
    unfold Isis.level2Table
    have hu' : u ∈ r.isisLocal2 ++ (if p.level1 then #[] else ext) := Array.mem_append_left _ hu
    split
    · obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
        (Array.mem_append_left
          (rec2.filter (Isis.best (rec2 ++ (res.1.filter (!·.isisAttach)).map (Isis.upgrade admin))).contains) hu')
      have := morePreferred_le hwm
      exact ⟨w, hw, hwn, by simp only at this; omega⟩
    · obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
        (Array.mem_append_left rec2 hu')
      have := morePreferred_le hwm
      exact ⟨w, hw, hwn, by simp only at this; omega⟩
  obtain ⟨w, hw, hwn, hwa⟩ := this
  have hrow := rows2 w hw
  have hw2 : w.protocol = .isisL2 := by
    rcases hrow.proto with h | h
    · exact h
    · have := hrow.admin; rw [h] at this; have := hord.el2; omega
  refine ⟨w, ?_, hwn, Or.inr hw2⟩
  simp only [Isis.sent]
  split
  · exact Array.mem_append_left _ hw
  · exact hw

end LeanBatfish.Model
