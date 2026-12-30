import LeanBatfishLib.Lemmas.Routing.IsisRoutes

/-!
# IS-IS distances

IS-IS metrics along adjacencies, for one prefix `L` and distances `d` to it (by router index),
such as shortest-path distances to the router that originates `L`:

* `IsisBound`: no level-1 table has an internal route for `L`, and every internal level-2 route
  for `L` has at least the router's distance as metric; one the router does not originate came
  over a level-2 adjacency from a router whose distance plus the adjacency's cost is at most its
  metric. Every update keeps it (`isisStep_bound`) when the router's own routes for `L` respect
  `d` and `d` satisfies the triangle inequality along level-2 adjacencies.
* `isisStep_le`: a route for `L` that reaches a router's level-2 candidates with metric `m`
  leaves it with an internal level-2 route of metric at most `m`, which it sends on, and an
  internal level-2 route of metric at most `m` offered to its main RIB.
* `bestBy_min`, `mainRibRoutes_min`: what tables and offers keep is never beaten.
-/

namespace LeanBatfish.Model

open Reasoning

/-! ## Minimality -/

/-- A route that `bestBy` keeps is beaten by no route of the same prefix. -/
theorem bestBy_min {key : Route → Nat × Nat} {rs : Array Route} {y : Route}
    (hy : y ∈ LeanBatfish.bestBy key rs) :
    ∀ x ∈ rs, x.network = y.network → Rib.morePreferred (key x) (key y) = false := by
  intro x hx hn
  unfold LeanBatfish.bestBy at hy
  have := (Array.mem_filter.mp (mem_dedup hy)).2
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  rcases this x hx with h | h
  · exact absurd hn h
  · exact h

/-- Not beaten, for the main RIB's order: a lower distance, or the same and a metric at most. -/
theorem le_of_morePreferred {a b : Nat × Nat} (h : Rib.morePreferred a b = false) :
    b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Rib.morePreferred, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp,
    beq_iff_eq] at h
  omega

/-- A route the main RIB keeps is beaten by no routing route offered for its prefix. -/
theorem mainRib_min {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    ∀ x ∈ rs, x.network = y.network → x.nonRouting = false →
      y.admin < x.admin ∨ (y.admin = x.admin ∧ y.metric ≤ x.metric) := by
  intro x hx hn hnr
  exact le_of_morePreferred (bestBy_min hy x (Array.mem_filter.mpr ⟨hx, by simp [hnr]⟩) hn)

/-- A route IS-IS offers the main RIB ranks no worse than any candidate of its prefix. -/
theorem mainRibRoutes_min {p : IsisProcess} {l1 l2 : Array Route} {y : Route}
    (hy : y ∈ Isis.mainRibRoutes p l1 l2) :
    y ∈ l1 ++ l2 ∧ y.nonRouting = false ∧ ∀ x ∈ l1 ++ l2, x.network = y.network →
      (x.isisAttach && p.level2) = false →
      rankLe (y.admin, if y.protocol == .isisL1 || y.protocol == .isisEl1 then 1 else 2, y.metric)
        (x.admin, if x.protocol == .isisL1 || x.protocol == .isisEl1 then 1 else 2, x.metric) =
        true := by
  unfold Isis.mainRibRoutes at hy
  obtain ⟨hy, hnr⟩ := Array.mem_filter.mp hy
  obtain ⟨hyc, hall⟩ := Array.mem_filter.mp hy
  refine ⟨(Array.mem_filter.mp hyc).1, by simpa using hnr, fun x hx hn hatt => ?_⟩
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  rcases hall x (Array.mem_filter.mpr ⟨hx, by simp [hatt]⟩) with h | h
  · exact absurd hn h
  · simpa [rankLe] using h

/-! ## The bound -/

/-- The IS-IS tables of router `r` (at index `i`), in state `x`, respect the distances `d` to
prefix `L`. -/
def IsisBound (L : Prefix) (d : Nat → Nat) (i : Nat) (r : Router) (x : RouterState) : Prop :=
  (∀ u ∈ x.isisL1, u.network = L → u.protocol ≠ .isisL1) ∧
  (∀ u ∈ x.isisL2, u.network = L → u.protocol = .isisL2 →
    d i ≤ u.metric ∧ (u ∈ r.isisLocal2 ∨ ∃ l ∈ r.isisLinks, l.adj.level = .level2 ∧
      u.nextHop = .ip l.adj.senderIp ∧ d l.sender + l.adj.cost ≤ u.metric))

theorem isisBound_empty {L : Prefix} {d : Nat → Nat} {i : Nat} {r : Router} :
    IsisBound L d i r {} := by
  simp [IsisBound]

theorem isisReceived_level {net : Array Router} {r : Router} {X : Nat → RouterState}
    {level : IsisLevel} {admin : RoutingProtocol → Nat} {rec : Array Route}
    (h : r.isisReceived net X level admin = .ok rec) {z : Route} (hz : z ∈ rec) :
    ∃ l ∈ r.isisLinks, l.adj.level = level ∧ ∃ y, z = Isis.receive admin l.adj y ∧
      ∃ k kp ka, net[l.sender]? = some k ∧ k.isis = some kp ∧ Isis.admins k.config = .ok ka ∧
        y ∈ Isis.sent ka kp level (X l.sender).isisL1 (X l.sender).isisL2 := by
  unfold Router.isisReceived at h
  obtain ⟨l, hl, zs, hzs, hz⟩ := mem_collect h hz
  refine ⟨l, Array.mem_toList_iff.mp hl, ?_⟩
  by_cases hlev : l.adj.level ≠ level
  · simp [hlev, pure, Except.pure] at hzs; subst hzs; simp at hz
  simp only [ne_eq, Classical.not_not] at hlev
  refine ⟨hlev, ?_⟩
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

theorem mem_level2Table {admin : RoutingProtocol → Nat} {p : IsisProcess}
    {own received l1 : Array Route} {u : Route} (hu : u ∈ Isis.level2Table admin p own received l1) :
    u ∈ own ∨ u ∈ received := by
  unfold Isis.level2Table at hu
  split at hu
  · rcases Array.mem_append.mp (mem_bestBy hu) with h | h
    · exact Or.inl h
    · exact Or.inr (Array.mem_filter.mp h).1
  · exact Array.mem_append.mp (mem_bestBy hu)

/-- What a router whose tables respect the bound sends at level 2: an internal route for `L` has
at least the router's distance as metric. -/
theorem sent_bound {L : Prefix} {d : Nat → Nat} {i : Nat} {r : Router} {x : RouterState}
    (hb : IsisBound L d i r x) (hg : IsisGood x) {ka : RoutingProtocol → Nat} {kp : IsisProcess}
    {y : Route} (hy : y ∈ Isis.sent ka kp .level2 x.isisL1 x.isisL2) (hyn : y.network = L)
    (hyp : y.protocol = .isisL2) : d i ≤ y.metric := by
  simp only [Isis.sent] at hy
  split at hy
  · rcases Array.mem_append.mp hy with hy | hy
    · exact (hb.2 y hy hyn hyp).1
    · exfalso
      obtain ⟨u, hu, rfl⟩ := Array.mem_map.mp hy
      have hu := (Array.mem_filter.mp hu).1
      have hun : u.network = L := by simpa [Isis.upgrade] using hyn
      have h1 := hb.1 u hu hun
      rcases (hg.1 u hu).1 with h | h
      · exact h1 h
      · simp [Isis.upgrade, h] at hyp
  · exact (hb.2 y hy hyn hyp).1

/-- **Updates keep the bound**, when the router's own routes respect it and `d` satisfies the
triangle inequality along its level-2 adjacencies. -/
theorem isisStep_bound {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (h : r.isisStep net X old = .ok res) {admin : RoutingProtocol → Nat}
    (hadm : Isis.admins r.config = .ok admin) (hr : IsisRouterOk r admin)
    {L : Prefix} {d : Nat → Nat} {i : Nat}
    (hloc1 : ∀ u ∈ r.isisLocal1, u.network ≠ L)
    (hloc2 : ∀ u ∈ r.isisLocal2, u.network = L → d i ≤ u.metric)
    (htri : ∀ l ∈ r.isisLinks, l.adj.level = .level2 → d i ≤ d l.sender + l.adj.cost)
    (hnb : ∀ l ∈ r.isisLinks, IsisGood (X l.sender) ∧
      ∀ k, net[l.sender]? = some k → IsisBound L d l.sender k (X l.sender)) :
    IsisBound L d i r { isisL1 := res.1, isisL2 := res.2.1 } := by
  cases hp : r.isis with
  | none =>
    unfold Router.isisStep at h
    simp [hp, pure, Except.pure] at h
    subst h
    simp [IsisBound]
  | some p =>
  obtain ⟨admin', ext, rec1, rec2, ha, hext, hrec1, hrec2, h1, h2, _⟩ := isisStep_parts h hp
  rw [hadm] at ha; cases ha
  have he := isisOwn_admin hext hr.keepsAdmin hr.exportKeeps hadm
  refine ⟨fun u hu hun => ?_, fun u hu hun hup => ?_⟩
  · rw [h1] at hu
    rcases Array.mem_append.mp (mem_bestBy hu) with hu | hu
    · rcases Array.mem_append.mp hu with hu | hu
      · exact absurd hun (hloc1 u hu)
      · split at hu
        · rw [(he u hu).1]; split <;> simp
        · simp at hu
    · obtain ⟨l, hl, hlev, y, rfl, k, kp, ka, hk, _, _, hy⟩ := isisReceived_level hrec1 hu
      simp only [Isis.sent] at hy
      exact (hnb l hl).2 k hk |>.1 y hy (by simpa [Isis.receive] using hun)
  · rw [h2] at hu
    rcases mem_level2Table hu with hu | hu
    · rcases Array.mem_append.mp hu with hu | hu
      · exact ⟨hloc2 u hu hun, Or.inl hu⟩
      · split at hu
        · simp at hu
        · have := (he u hu).1
          rw [hup] at this; split at this <;> simp at this
    · obtain ⟨l, hl, hlev, y, rfl, k, kp, ka, hk, _, _, hy⟩ := isisReceived_level hrec2 hu
      have hyp : y.protocol = .isisL2 := by simpa [Isis.receive] using hup
      have hyn : y.network = L := by simpa [Isis.receive] using hun
      have hdy := sent_bound ((hnb l hl).2 k hk) (hnb l hl).1 hy hyn hyp
      have ht := htri l hl hlev
      simp only [Isis.receive]
      exact ⟨by omega, Or.inr ⟨l, hl, hlev, rfl, by omega⟩⟩

/-! ## Spreading with metrics -/

/-- A route for `L` with the level-2 internal distance among a router's level-2 candidates
leaves an internal level-2 route for `L` in its table, with at most its metric. -/
theorem level2Table_le {admin : RoutingProtocol → Nat} {p : IsisProcess}
    {own received l1 : Array Route} (hord : AdminOrder admin)
    (hrows : ∀ u ∈ Isis.level2Table admin p own received l1, Row admin .level2 u)
    (hl1 : ∀ u ∈ l1, u.network = L → u.protocol = .isisEl1)
    {z : Route} (hz : z ∈ own ++ received) (hzn : z.network = L) (hza : z.admin = admin .isisL2) :
    ∃ w ∈ Isis.level2Table admin p own received l1, w.network = L ∧ w.protocol = .isisL2 ∧
      w.metric ≤ z.metric := by
  have finish : ∀ w, Row admin .level2 w →
      w.admin < z.admin ∨ (w.admin = z.admin ∧ w.metric ≤ z.metric) →
      w.protocol = .isisL2 ∧ w.metric ≤ z.metric := by
    intro w hrow hle
    have hwp : w.protocol = .isisL2 := by
      rcases hrow.proto with h | h
      · exact h
      · exfalso; have := hrow.admin; rw [h] at this; have := hord.el2; omega
    refine ⟨hwp, ?_⟩
    have := hrow.admin; rw [hwp] at this
    omega
  unfold Isis.level2Table at hrows ⊢
  split
  · rename_i hb
    simp only [hb, ↓reduceIte] at hrows
    -- `z` is staged, or beaten by a staged received route.
    have hstaged : ∃ m ∈ own ++ received.filter
        (Isis.best (received ++ (l1.filter (!·.isisAttach)).map (Isis.upgrade admin))).contains,
        m.network = L ∧ (m.admin < z.admin ∨ (m.admin = z.admin ∧ m.metric ≤ z.metric)) := by
      rcases Array.mem_append.mp hz with hz | hz
      · exact ⟨z, Array.mem_append_left _ hz, hzn, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
      · obtain ⟨m, hm, hmn, hmz⟩ := bestBy_least (key := fun r => (r.admin, r.metric))
          (Array.mem_append_left ((l1.filter (!·.isisAttach)).map (Isis.upgrade admin)) hz)
        have hmz := le_of_morePreferred hmz
        simp only at hmz
        rcases Array.mem_append.mp (mem_bestBy hm) with hm' | hm'
        · exact ⟨m, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hm', Array.contains_iff_mem.mpr hm⟩),
            hmn.trans hzn, hmz⟩
        · exfalso
          obtain ⟨u, hu, rfl⟩ := Array.mem_map.mp hm'
          have hu := (Array.mem_filter.mp hu).1
          have hun : u.network = L := by simpa [Isis.upgrade] using hmn.trans hzn
          have hua : (Isis.upgrade admin u).admin = admin .isisEl2 := by
            simp [Isis.upgrade, hl1 u hu hun]
          rw [hua, hza] at hmz
          have := hord.el2
          omega
    obtain ⟨m, hm, hmn, hmz⟩ := hstaged
    obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric)) hm
    have hwm := le_of_morePreferred hwm
    simp only at hwm
    obtain ⟨h1, h2⟩ := finish w (hrows w hw) (by omega)
    exact ⟨w, hw, hwn.trans hmn, h1, h2⟩
  · obtain ⟨w, hw, hwn, hwm⟩ := bestBy_least (key := fun r => (r.admin, r.metric)) hz
    have hwm := le_of_morePreferred hwm
    simp only at hwm
    have hb : ¬ (p.level1 && p.level2) = true := by assumption
    rw [if_neg hb] at hrows
    obtain ⟨h1, h2⟩ := finish w (hrows w hw) hwm
    exact ⟨w, hw, hwn.trans hzn, h1, h2⟩

/-- An internal level-2 route for `L` in the level-2 table makes IS-IS offer the main RIB an
internal level-2 route for `L` with at most its metric, when the level-1 table has only external
routes for `L`. -/
theorem mainRibRoutes_le {admin : RoutingProtocol → Nat} {p : IsisProcess} {l1 l2 : Array Route}
    (hord : AdminOrder admin) (hrows1 : ∀ u ∈ l1, Row admin .level1 u)
    (hrows2 : ∀ u ∈ l2, Row admin .level2 u) {L : Prefix} (hL : L ≠ defaultPrefix)
    (hl1 : ∀ u ∈ l1, u.network = L → u.protocol ≠ .isisL1) {w : Route} (hw : w ∈ l2)
    (hwn : w.network = L) (hwp : w.protocol = .isisL2) :
    ∃ y ∈ Isis.mainRibRoutes p l1 l2, y.network = L ∧ y ∈ l2 ∧ y.protocol = .isisL2 ∧
      y.metric ≤ w.metric := by
  have hwa : w.admin = admin .isisL2 := by rw [(hrows2 w hw).admin, hwp]
  have hwatt : w.isisAttach = false := by
    cases h : w.isisAttach
    · rfl
    · exact absurd ((hrows2 w hw).attach h ▸ hwn).symm hL
  have hnr : ∀ x ∈ l1 ++ l2, x.network = w.network → x.nonRouting = true → w.admin < x.admin := by
    intro x hx _ hxr
    have key : x.admin = admin x.protocol ∧ (x.protocol = .isisEl1 ∨ x.protocol = .isisEl2) := by
      rcases Array.mem_append.mp hx with hx | hx
      · exact ⟨(hrows1 x hx).admin, (hrows1 x hx).nonRouting hxr⟩
      · exact ⟨(hrows2 x hx).admin, (hrows2 x hx).nonRouting hxr⟩
    obtain ⟨hxa, hxp⟩ := key
    have := hord.el1
    have := hord.el2
    rcases hxp with hxp | hxp <;> rw [hwa, hxa, hxp] <;> omega
  obtain ⟨y, hy, hyn⟩ := mainRibRoutes_has (p := p) (Array.mem_append_right l1 hw) hwatt hnr
  obtain ⟨hyl, _, hmin⟩ := mainRibRoutes_min hy
  have hr := hmin w (Array.mem_append_right l1 hw) hyn.symm (by simp [hwatt])
  simp only [rankLe, hwp, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte,
    decide_eq_true_eq, Bool.and_eq_true] at hr
  rw [hwn] at hyn
  rcases Array.mem_append.mp hyl with hy1 | hy2
  · exfalso
    have hrow := hrows1 y hy1
    have hyp : y.protocol = .isisEl1 := by
      rcases hrow.proto with h | h
      · exact absurd h (hl1 y hy1 hyn)
      · exact h
    have := hrow.admin; rw [hyp] at this
    have := hord.el1
    rw [hyp] at hr; simp at hr
    omega
  · have hrow := hrows2 y hy2
    have hyp : y.protocol = .isisL2 := by
      rcases hrow.proto with h | h
      · exact h
      · exfalso; have := hrow.admin; rw [h] at this; have := hord.el2
        rw [h] at hr; simp at hr; omega
    have := hrow.admin; rw [hyp] at this
    rw [hyp] at hr; simp at hr
    exact ⟨y, hy, hyn, hy2, hyp, by omega⟩

end LeanBatfish.Model
