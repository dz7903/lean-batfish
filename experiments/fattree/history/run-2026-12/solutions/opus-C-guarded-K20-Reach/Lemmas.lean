import LeanBatfishLib

/-!
# Two facts about a router's update

* `localBest_network`: the locally originated routes a BGP RIB considers include a route for
  every prefix a route was originated for.
* `exports_mem_keep`: a router sends the export of each best path it keeps for export, which
  is the case of an active one (`exports_mem`) and of one it originated itself when it exports
  from its BGP RIB.
-/

open LeanBatfish LeanBatfish.Model

namespace FatTree.Sol

/-- One step of `localBest`. -/
def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) :
    localBest p rs = rs.foldl (lbStep p) #[] := rfl

theorem lbStep_net (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∀ y ∈ acc, ∃ y' ∈ lbStep p acc r, y'.network = y.network) ∧
      ∃ y' ∈ lbStep p acc r, y'.network = r.network := by
  dsimp only [lbStep]
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    rw [getElem!_pos acc i hlt]
    split
    · simp only [Array.set!]
      refine ⟨fun y hy => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : j = i
        · subst hji
          refine ⟨r, Array.mem_of_getElem? (i := j) ?_, hpi.1.symm⟩
          simp [hj]
        · refine ⟨acc[j], Array.mem_of_getElem? (i := j) ?_, rfl⟩
          simp [Ne.symm hji, hj]
      · exact Array.mem_of_getElem? (i := i) (by simp [hlt])
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  rw [localBest_eq, ← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl (lbStep p) acc, y'.network = y.network) ∧
      (∀ x ∈ l, ∃ y ∈ l.foldl (lbStep p) acc, y.network = x.network) from (this l #[]).2 x hx
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun x hx => by cases hx⟩
  | cons a as ih =>
    intro acc
    obtain ⟨h1, h2⟩ := lbStep_net p acc a
    obtain ⟨k1, k2⟩ := ih (lbStep p acc a)
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨y', hy', he⟩ := h1 y hy
      obtain ⟨y'', hy'', he'⟩ := k1 y' hy'
      exact ⟨y'', hy'', he'.trans he⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y', hy', he⟩ := h2
        obtain ⟨y'', hy'', he'⟩ := k1 y' hy'
        exact ⟨y'', hy'', he'.trans he⟩
      · exact k2 x hx


/-- A router sends, over a session without add-path, the export of each of its best paths that
it keeps for export: one it originated, when it exports from its BGP RIB, or an active one. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ ∃ a, r.bgp = some a ∧ a.receivedFrom = .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hkeep with ⟨hc, a, ha, hs⟩ | hact
      · simp [hc, ha, hs, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Sol
