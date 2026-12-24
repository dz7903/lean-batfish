import LeanBatfishLib

/-!
# Auxiliary facts about one router's update

Small facts about route selection and export that the CB-graph's conditions need.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem fold_net (f : Array Route → Route → Array Route)
    (hf : ∀ acc r q, ((∃ y ∈ acc, y.network = q) ∨ r.network = q) → ∃ y ∈ f acc r, y.network = q)
    (q : Prefix) : ∀ (rs : List Route) (acc : Array Route),
      ((∃ y ∈ acc, y.network = q) ∨ ∃ r ∈ rs, r.network = q) → ∃ y ∈ rs.foldl f acc, y.network = q
  | [], acc, h => by
    rcases h with h | ⟨r, hr, _⟩
    · exact h
    · cases hr
  | r :: rs, acc, h => by
    simp only [List.foldl_cons]
    apply fold_net f hf q rs
    rcases h with h | ⟨r', hr', hq⟩
    · exact Or.inl (hf acc r q (Or.inl h))
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact Or.inl (hf acc r' q (Or.inr hq))
      · exact Or.inr ⟨r', hr', hq⟩

/-- `localBest` keeps a route of each network. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {r : Route} (hr : r ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = r.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_net _ ?_ r.network rs.toList #[] (Or.inr ⟨r, Array.mem_toList_iff.mpr hr, rfl⟩)
  intro acc r q h
  dsimp only
  split
  · rcases h with ⟨y, hy, hq⟩ | hq
    · exact ⟨y, Array.mem_push_of_mem _ hy, hq⟩
    · exact ⟨r, Array.mem_push_self, hq⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hnet : acc[i].network = r.network := hpi.1
    split
    · rw [Array.set!_eq_setIfInBounds]
      rcases h with ⟨y, hy, hq⟩ | hq
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_setIfInBounds hlt, by rw [← hq, hnet]⟩
        · refine ⟨acc[j], ?_, hq⟩
          have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
          have := Array.getElem_mem hj'
          rwa [Array.getElem_setIfInBounds hj, ite_eq_right_iff.mpr (fun h => absurd h hij)] at this
      · exact ⟨r, Array.mem_setIfInBounds hlt, hq⟩
    · rcases h with ⟨y, hy, hq⟩ | hq
      · exact ⟨y, hy, hq⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, by rw [hnet, hq]⟩
/-- The BGP RIB selects at most one best path per network. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hpx⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hqy⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp : x.network = p :=
    (arrivalOrder_network (mem_keepBest (mem_bestPath hpx))).2
  have hyq : y.network = q :=
    (arrivalOrder_network (mem_keepBest (mem_bestPath hqy))).2
  have : p = q := by rw [← hxp, ← hyq, hn]
  subst this
  rw [hpx] at hqy
  exact Option.some.inj hqy

/-- The main RIB has no non-routing route. -/
theorem mainRib_routing {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

/-- A router sends the export of a best path it keeps for export: active in its main RIB, or
originated by itself when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self)) {e : Route}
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- What a router sends fits two predicates when it fits each. -/
theorem SendFitsP.and {block : Prefix → Bool} {P Q : Route → Prop} {k : Router}
    {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {x : Route}
    (hP : SendFitsP block P k s c s' x) (hQ : SendFitsP block Q k s c s' x) :
    SendFitsP block (fun z => P z ∧ Q z) k s c s' x :=
  ⟨fun y hy z hz hin => ⟨hP.1 y hy z hz hin, hQ.1 y hy z hz hin⟩,
   fun hb y hy z hz hin => ⟨hP.2 hb y hy z hz hin, hQ.2 hb y hy z hz hin⟩⟩

end FatTree.Plain.K20.Sol
