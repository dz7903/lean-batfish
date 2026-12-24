import LeanBatfishLib

/-! # Small facts about the semantics -/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model Reasoning

/-- `exports_mem`, for a best path kept because it is local (`exportBgpFromBgpRib`) or active. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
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
    · rcases hkeep with hkeep | hkeep
      · simp only [Bool.and_eq_true] at hkeep
        simp [hkeep, he, bind, Except.bind, pure, Except.pure]
      · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- An import over a session without import policy records the session's remote address. -/
theorem importRoute_receivedFrom {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hpol : (s.localEnd.af.importPolicy.bind c.routingPolicies.find?) = none)
    (h : Bgp.importRoute c s x = .ok (some y)) :
    y.bgp.map (·.receivedFrom) = some (.ip s.remoteIp) := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some a =>
    cases hn : x.nextHopIp? with
    | none => simp only [hb, hn] at h; split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
    | some nh =>
      simp only [hb, hn, hpol] at h
      split at h
      · simp [pure, Except.pure] at h
      · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        rfl

/-- Redistribution never takes BGP routes. -/
theorem redistribute_bgp {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (hx : x.isBgpRoute = true)
    (h : Bgp.redistribute c p pol mech x = .ok (some y)) : False := by
  unfold Bgp.redistribute at h
  simp [hx, pure, Except.pure] at h

/-- A routing route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A routing route is in the main RIB when every routing route offered for its prefix has its
distance and metric. -/
theorem mem_mainRib_of_sameKey {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hsame : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    rw [hsame y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · exact Or.inl hyn

end FatTreeTrial

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model

/-- What `localBest` groups routes by. -/
def lkey (x : Route) : Prefix × OriginMechanism :=
  (x.network, (x.bgp.map (·.originMechanism)).getD .learned)

theorem set_keeps_key {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hk : lkey acc[i] = lkey r) {z : Prefix × OriginMechanism} (hz : ∃ y ∈ acc, lkey y = z) :
    ∃ y ∈ acc.set! i r, lkey y = z := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
  refine ⟨(acc.setIfInBounds i r)[j], Array.getElem_mem hj', ?_⟩
  rw [Array.getElem_setIfInBounds hj]
  split
  · subst_vars; exact hk.symm
  · rfl

/-- `localBest` keeps a route of each prefix and origin mechanism. -/
theorem localBest_key (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, lkey y = lkey x := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, lkey y = lkey x) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        lkey y = lkey x from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- the step keeps every key and has the key of `a`
    have hstep : ∀ z, (z = lkey a ∨ ∃ y ∈ acc, lkey y = z) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc), lkey y = z := by
      intro z hz
      dsimp only
      split
      · rcases hz with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hk : lkey acc[i] = lkey a := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          simp [lkey, hpi.1, hpi.2]
        have hz' : ∃ y ∈ acc, lkey y = z := by
          rcases hz with rfl | h
          · exact ⟨acc[i], Array.getElem_mem hlt, hk⟩
          · exact h
        split
        · exact set_keeps_key hlt hk hz'
        · exact hz'
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (hstep _ (Or.inr h))

end FatTreeTrial
