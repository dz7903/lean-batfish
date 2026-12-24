import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# General lemmas about one router's update, used by the CB-graph's verification conditions
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route that no offered route of its prefix beats. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A routing route of distance 0 and metric 0 is never beaten. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs :=
  mem_mainRib_of_min hs hnr fun y _ _ _ => by
    simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A route all of whose rivals have its distance and metric is kept. -/
theorem mem_mainRib_of_same {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hsame : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      y.admin = s.admin ∧ y.metric = s.metric) : s ∈ mainRib rs :=
  mem_mainRib_of_min hs hnr fun y hy hn hynr => by
    obtain ⟨h1, h2⟩ := hsame y hy hn hynr
    simp [Rib.morePreferred, Rib.mainPreference, h1, h2]

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export (`keep` in `Router.exportPairs`). -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true)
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

/-- Without an import policy, an imported route records the session's remote address. -/
theorem importRoute_receivedFrom {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hpol : s.localEnd.af.importPolicy = none) (h : Bgp.importRoute c s x = .ok (some y)) :
    y.bgp.map (·.receivedFrom) = some (.ip s.remoteIp) ∧ y.network = x.network := by
  unfold Bgp.importRoute at h
  simp only [hpol, Option.bind_none, pure, Except.pure, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp))

/-- `localBest` keeps a route of each network it is given one of. -/
theorem localBest_exists {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  -- Invariant: every network seen so far has a route in the accumulator, and the accumulator
  -- keeps the networks it has.
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right
        split
        · exact ⟨x, Array.mem_push_self, rfl⟩
        · rename_i i hi
          have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨hlt, hget, _⟩ := hi'
          simp only [Bool.and_eq_true, beq_iff_eq] at hget
          split
          · refine ⟨x, ?_, rfl⟩
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            exact Array.mem_set hlt
          · exact ⟨_, Array.getElem_mem hlt, hget.1⟩
      · exact Or.inl h
    · right
      split
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        obtain ⟨hlt, hget, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hget
        split
        · -- The route at `i` is replaced by `a`, of the same network.
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
          by_cases hji : j = i
          · subst hji
            refine ⟨a, ?_, ?_⟩
            · simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              exact Array.mem_set hlt
            · rw [← hyn, ← hget.1]
          · refine ⟨acc[j], ?_, hyn⟩
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            have : (acc.set i a hlt)[j]'(by simpa using hj) = acc[j] := by
              rw [Array.getElem_set]; simp [Ne.symm hji]
            rw [← this]
            exact Array.getElem_mem _
        · exact ⟨y, hy, hyn⟩

/-- Comparing two learned routes of equal weight, local preference and protocol: the shorter
AS path wins. -/
theorem prefCmp_shorter {c s : Route}
    (hw : (c.bgp.getD {}).weight = (s.bgp.getD {}).weight)
    (hl : (c.bgp.getD {}).localPreference = (s.bgp.getD {}).localPreference)
    (hp : c.protocol = s.protocol)
    (hlen : (s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  unfold Bgp.prefCmp
  simp only [hw, hl, hp, Bgp.cmpHigher, Bgp.cmpLower]
  have h1 : ¬ (s.bgp.getD {}).asPath.length > (c.bgp.getD {}).asPath.length := by omega
  simp [hlen, h1]

/-! ## Valley-free paths by computation -/

/-- `UpThenDown`, decided: some split point. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- `ValleyFree`, decided. -/
def valleyFreeB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

theorem valleyFree_of {N : Network} {i : Fin N.size} {r : Route} (h : valleyFreeB N i r = true) :
    ValleyFree N i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

end FatTree.Plain.K4.Sol
