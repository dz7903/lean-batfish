import LeanBatfishLib

/-!
# Facts about one update, for the CB-graph's conditions

What a router sends of a best path it keeps (`exports_mem'`, the library's `exports_mem` for
the routes the router originated as well), the routes of least distance that the main RIB
keeps (`mem_mainRib_min`), and the prefixes the selection of locally originated routes keeps
(`localBest_network`).
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export: one active in its main RIB, or, when it exports from its BGP RIB, one it
originated. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The main RIB keeps a routing route of distance and metric 0. -/
theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem states_at (N : Network) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  simp [Network.states]

/-- One step of `localBest`. -/
def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) :
    localBest p rs = rs.foldl (lbStep p) #[] := rfl

/-- One step of `localBest` keeps a route of each prefix it had, and has one of the new
route's. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∀ q, (∃ z ∈ acc, z.network = q) → ∃ z ∈ lbStep p acc r, z.network = q) ∧
      ∃ z ∈ lbStep p acc r, z.network = r.network := by
  unfold lbStep
  dsimp only
  split
  · exact ⟨fun q ⟨z, hz, hq⟩ => ⟨z, Array.mem_push_of_mem _ hz, hq⟩,
      ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hnet : acc[i].network = r.network := hpi.1
    split
    · have hmem : ∀ j (hj : j < acc.size), j ≠ i → acc[j] ∈ acc.set! i r := by
        intro j hj hji
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.mem_iff_getElem]
        refine ⟨j, by simpa using hj, ?_⟩
        rw [Array.getElem_setIfInBounds] <;> simp_all [Ne.symm hji]
      have hr : r ∈ acc.set! i r := by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.mem_iff_getElem]
        exact ⟨i, by simpa using hlt, by simp⟩
      refine ⟨fun q ⟨z, hz, hq⟩ => ?_, ⟨r, hr, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
      by_cases hji : j = i
      · subst hji; exact ⟨r, hr, hnet ▸ hq⟩
      · exact ⟨acc[j], hmem j hj hji, hq⟩
    · exact ⟨fun q h => h, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩

/-- `localBest` keeps a route of every prefix it is given one of. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  rw [localBest_eq, ← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ q, (∃ z ∈ acc, z.network = q) → ∃ z ∈ l.foldl (lbStep p) acc, z.network = q) ∧
      ∀ y ∈ l, ∃ z ∈ l.foldl (lbStep p) acc, z.network = y.network from (h _ _).2 x hx
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun q h => h, fun y hy => by cases hy⟩
  | cons a as ih =>
    intro acc
    obtain ⟨h1, h2⟩ := localBest_step p acc a
    refine ⟨fun q h => (ih _).1 q (h1 q h), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (ih _).1 _ h2
    · exact (ih _).2 y hy

end LeanBatfish.Model
