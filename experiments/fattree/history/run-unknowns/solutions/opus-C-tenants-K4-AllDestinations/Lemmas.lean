import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

* `localBest_network`: the locally originated routes keep a route for every prefix they are
  given one for;
* `mem_mainRib_of_zero`: the main RIB keeps a routing route of distance and metric 0 (a
  connected route);
* `exports_mem_inactive`: over a session that advertises inactive routes, a router sends the
  export of each of its best paths.
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem mem_setIfInBounds_of_lt {acc : Array Route} {i : Nat} (hi : i < acc.size) (r : Route) :
    r ∈ acc.setIfInBounds i r := by
  have h : (acc.setIfInBounds i r)[i]'(by simpa using hi) = r := by
    simp
  have hm := Array.getElem_mem (xs := acc.setIfInBounds i r) (i := i) (by simpa using hi)
  rwa [h] at hm

theorem localBest_step_mem (p : BgpProcess) (acc : Array Route) (r : Route) (N : Prefix)
    (h : ∃ y ∈ acc, y.network = N) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = N := by
  obtain ⟨y, hy, hyN⟩ := h
  simp only []
  split
  · exact ⟨y, Array.mem_push_of_mem _ hy, hyN⟩
  · rename_i i hi
    split
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
      have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hilt, hpi, -⟩ := hi'
      by_cases hij : i = j
      · subst hij
        refine ⟨r, ?_, ?_⟩
        · simp only [Array.set!_eq_setIfInBounds]
          exact mem_setIfInBounds_of_lt hilt r
        · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          rw [← hyN, ← hpi.1]
      · refine ⟨acc[j], ?_, hyN⟩
        simp only [Array.set!_eq_setIfInBounds]
        have : (acc.setIfInBounds i r)[j]'(by rw [Array.size_setIfInBounds]; exact hj) = acc[j] := by
          rw [Array.getElem_setIfInBounds] <;> simp_all
        rw [← this]
        exact Array.getElem_mem _
    · exact ⟨y, hy, hyN⟩

theorem localBest_step_self (p : BgpProcess) (acc : Array Route) (r : Route) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = r.network := by
  simp only []
  split
  · exact ⟨r, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hilt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · refine ⟨r, ?_, rfl⟩
      simp only [Array.set!_eq_setIfInBounds]
      exact mem_setIfInBounds_of_lt hilt r
    · refine ⟨acc[i], Array.getElem_mem _, hpi.1⟩

/-- The locally originated routes keep a route for every prefix they are given one for. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step_self p acc x)
      · exact Or.inl h
    · exact Or.inr (localBest_step_mem p acc a _ h)

/-- The main RIB keeps a routing route of administrative distance and metric 0. -/
theorem mem_mainRib_of_zero {rs : Array Route} {y : Route} (hy : y ∈ rs)
    (hnr : y.nonRouting = false) (hadm : y.admin = 0) (hmet : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro r' _
  right
  simp [Rib.morePreferred, Rib.mainPreference, hadm, hmet]

open Reasoning in
/-- Over a session that advertises inactive routes and has no add-path, a router sends the export
of each of its best paths. -/
theorem exports_mem_inactive {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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

end FatTree.Tenants.K4.Sol

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Policy LeanBatfish.Smt

/-- A community list of two lines, each permitting one community, matches a set when the set has
one of them. (The staged resolver does not handle such lists; this lets the interpreter's
unfolding read them.) -/
theorem eval_acl_pair (ctx : CommunityContext) (fuel : Nat) (c1 c2 : Community) (s : CommunitySet) :
    CommunitySetMatchExpr.eval ctx (fuel + 3)
      (.acl #[(.permit, .hasCommunity (.is c1)), (.permit, .hasCommunity (.is c2))]) s =
      pure (s.contains c1 || s.contains c2) := by
  simp only [CommunitySetMatchExpr.eval]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, CommunityMatchExpr.eval, anyM_is, toArray_contains]
  cases h1 : s.contains c1 <;> cases h2 : s.contains c2 <;> simp <;> rfl

end FatTree.Tenants.K4.Sol
