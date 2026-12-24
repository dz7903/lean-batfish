import LeanBatfishLib

/-!
# Generic facts used by the proof
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- A routing route with distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mem_set!_or {acc : Array Route} {i : Nat} {r y : Route} (hy : y ∈ acc) :
    y ∈ acc.set! i r ∨ ∃ h : i < acc.size, acc[i] = y := by
  by_cases hi : i < acc.size
  · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hi]
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
    by_cases hij : i = j
    · subst hij; exact Or.inr ⟨hi, rfl⟩
    · left
      rw [Array.mem_iff_getElem]
      refine ⟨j, by simpa using hj, ?_⟩
      rw [Array.getElem_set]; simp [hij]
  · left
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_neg hi]; exact hy

theorem set!_mem_self {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size) :
    r ∈ acc.set! i r := by
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hi]
  rw [Array.mem_iff_getElem]
  exact ⟨i, by simpa using hi, by simp⟩

/-- The step of `localBest`. -/
def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) : localBest p rs = rs.foldl (lbStep p) #[] :=
  rfl

theorem lbStep_keeps (p : BgpProcess) (acc : Array Route) (a z : Route) (hz : z ∈ acc ∨ z = a) :
    ∃ y ∈ lbStep p acc a, y.network = z.network := by
  unfold lbStep
  simp only []
  split
  · rcases hz with hz | rfl
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · exact ⟨z, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · rcases hz with hz | rfl
      · rcases mem_set!_or (i := i) (r := a) hz with h | ⟨_, h⟩
        · exact ⟨z, h, rfl⟩
        · exact ⟨a, set!_mem_self hlt, by rw [← h, hnet]⟩
      · exact ⟨z, set!_mem_self hlt, rfl⟩
    · rcases hz with hz | rfl
      · exact ⟨z, hz, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩

/-- `localBest` keeps a route for every network it is given one for. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  rw [localBest_eq, ← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (lbStep p) acc, y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (lbStep_keeps p acc x x (Or.inr rfl)))
      · by_cases hh : ∃ y ∈ lbStep p acc a, y.network = x.network
        · exact ih _ (Or.inr hh)
        · exact ih _ (Or.inl h)
    · obtain ⟨w, hw, hwy⟩ := lbStep_keeps p acc a y (Or.inl hy)
      exact ih _ (Or.inr ⟨w, hw, hwy.trans hyx⟩)

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A BGP protocol. -/
abbrev IsBgpProto (x : Route) : Prop := x.protocol = .bgp ∨ x.protocol = .ibgp

theorem redistribute_proto {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    IsBgpProto y := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; left; rw [process_protocol ho]; rfl
    · cases h

theorem importRoute_proto {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : IsBgpProto y := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp only [IsBgpProto]; by_cases hE : s.isEbgp <;> simp [hE]; done))
  all_goals
    rename_i ho _
    subst h
    rw [IsBgpProto, process_protocol ho]
    by_cases hE : s.isEbgp <;> simp [hE]

/-- The candidates of a router without announcements, aggregates, or input are BGP routes. -/
theorem bgpCandidates_proto {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, IsBgpProto y := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, hi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_proto hr
  · rw [hann] at ha; simp at ha
  · exact importRoute_proto hi
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Irregular.K12.Proof
