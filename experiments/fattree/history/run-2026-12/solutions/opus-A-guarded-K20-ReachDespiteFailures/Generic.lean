import LeanBatfishLib

/-!
# Generic lemmas: exports of self-originated routes, `localBest`, runs, pigeonhole
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- A router sends, over a session without add-path, the export of each of its best paths that
it originated itself, when it exports from its BGP RIB. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hfb : k.config.exportBgpFromBgpRib = true)
    (hself : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · simp [hfb, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_net (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize (#[] : Array Route) = acc0
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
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
    -- The step keeps a route of every network it had, and has one of `a`'s.
    have hstep : ∀ n, (n = a.network ∨ ∃ y ∈ acc, y.network = n) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = n := by
      intro n hn
      simp only []
      split
      · rcases hn with rfl | ⟨y, hy, hyn⟩
        · exact ⟨a, Array.mem_push.mpr (Or.inr rfl), rfl⟩
        · exact ⟨y, Array.mem_push.mpr (Or.inl hy), hyn⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          exact hpi.1
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hn with rfl | ⟨y, hy, hyn⟩
          · refine ⟨a, ?_, rfl⟩
            rw [Array.mem_iff_getElem]
            refine ⟨i, by simp [Array.set!, hlt], ?_⟩
            simp [Array.set!, Array.getElem_setIfInBounds]
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hnet.symm.trans hyn⟩
              rw [Array.mem_iff_getElem]
              refine ⟨i, by simp [Array.set!, hlt], ?_⟩
              simp [Array.set!, Array.getElem_setIfInBounds]
            · refine ⟨acc[j], ?_, hyn⟩
              rw [Array.mem_iff_getElem]
              refine ⟨j, by simp [Array.set!, hj], ?_⟩
              simp only [Array.set!]
              rw [Array.getElem_setIfInBounds hj]
              simp [hij]
        · rcases hn with rfl | h
          · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
          · exact h
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (hstep _ (Or.inr h))

/-! ## Pigeonhole -/

theorem len_split {α : Type} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih] <;> omega

/-- If each element of `F` rules out at most one element of `paths` and `F` is shorter, some
element of `paths` is ruled out by none. -/
theorem exists_free {α β : Type} (hits : β → α → Bool) :
    ∀ (F : List β) (paths : List α), (∀ f, (paths.filter (hits f)).length ≤ 1) →
      F.length < paths.length → ∃ P ∈ paths, ∀ f ∈ F, hits f P = false := by
  intro F
  induction F with
  | nil =>
    intro paths _ hlen
    match paths, hlen with
    | P :: _, _ => exact ⟨P, List.mem_cons_self, by simp⟩
  | cons f F ih =>
    intro paths h1 hlen
    have hsplit := len_split (hits f) paths
    have h1f := h1 f
    obtain ⟨P, hP, hfree⟩ := ih (paths.filter fun x => !hits f x)
      (fun g => Nat.le_trans (((List.filter_sublist (l := paths)).filter (hits g)).length_le) (h1 g))
      (by simp at hlen; omega)
    refine ⟨P, (List.mem_filter.mp hP).1, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simpa using (List.mem_filter.mp hP).2
    · exact hfree g hg

end FatTree.Trial
