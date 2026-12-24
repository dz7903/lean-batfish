import LeanBatfishLib

/-!
# General lemmas about one router's update

What the CB-graph's conditions need beyond the library: base routes of distance 0 stay in the
main RIB, a BGP RIB selects one route per prefix, a router exports its local routes, locally
originated routes keep a route per prefix, and dominance of shorter learned routes (by the
solver).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A routing route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A BGP RIB selects at most one best path per prefix. -/
theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (h : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp : x.network = p := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq : y.network = q := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have hpq : p = q := hxp.symm.trans (h.trans hyq)
  subst hpq
  rw [hp] at hq
  exact Option.some.inj hq

/-- A router sends, over a session without add-path, the export of each best path it keeps
(`exports_mem`, with the condition `exportPairs` keeps a route by). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep, ↓reduceIte]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Learned routes at least `d` long, with the default weight and local preference. -/
def LearnedD (d : Nat) (c : Route) : Prop :=
  ∃ a, c.bgp = some a ∧ c.protocol = .bgp ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    a.originMechanism = .learned ∧ d ≤ a.asPath.length

/-- Routes exactly `d` long. -/
def ShortD (d : Nat) (c : Route) : Prop := c.asPath.length = d

/-- Among learned routes at least `d` long, those exactly `d` long win. -/
theorem dominates_short (d : Nat) : Dominates (LearnedD d) (ShortD d) := by
  dominates_vc [LearnedD, ShortD, Route.asPath, Option.map_some, Option.getD_some,
    Option.map_none, Option.getD_none]

/-- One step of `localBest` keeps a route of every network it had, and has one of the new
route's network. -/
theorem localBest_step {acc : Array Route} {r : Route} {i : Nat}
    (hi : i < acc.size) (hnet : acc[i].network = r.network) :
    (∀ y ∈ acc, ∃ y' ∈ acc.set! i r, y'.network = y.network) ∧ r ∈ acc.set! i r := by
  have hsz : (acc.set! i r).size = acc.size := by simp [Array.set!_eq_setIfInBounds]
  have hr : r ∈ acc.set! i r := by
    have := Array.getElem_mem (xs := acc.set! i r) (i := i) (by rw [hsz]; exact hi)
    simpa [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi] using this
  refine ⟨fun y hy => ?_, hr⟩
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij
    exact ⟨r, hr, hnet.symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    have := Array.getElem_mem (xs := acc.set! i r) (i := j) (by rw [hsz]; exact hj)
    simpa [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hj, hij] using this

/-- The step of `localBest`. -/
abbrev localStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localStep_spec (p : BgpProcess) (acc : Array Route) (a : Route) :
    (∀ y ∈ acc, ∃ y' ∈ localStep p acc a, y'.network = y.network) ∧
      ∃ y' ∈ localStep p acc a, y'.network = a.network := by
  unfold localStep
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, a, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · obtain ⟨h1, h2⟩ := localBest_step hlt hp.1
      exact ⟨h1, a, h2, rfl⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, acc[i], Array.getElem_mem _, hp.1⟩

/-- `localBest` keeps a route of every network it is given one of. -/
theorem localBest_exists (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  have key : ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (localStep p) acc, y.network = x.network := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons a as ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      have hs := localStep_spec p acc a
      rcases h with h | ⟨y, hy, hyx⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr hs.2
        · exact Or.inl h
      · obtain ⟨y', hy', hyy⟩ := hs.1 y hy
        exact Or.inr ⟨y', hy', hyy.trans hyx⟩
  have := key rs.toList #[] (Or.inl (Array.mem_toList_iff.mpr hx))
  rw [Array.foldl_toList] at this
  exact this

end FatTree.Plain.K4.Sol
