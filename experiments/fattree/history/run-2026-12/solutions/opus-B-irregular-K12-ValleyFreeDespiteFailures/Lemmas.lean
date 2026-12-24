import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Generic lemmas about one router's update, for the CB-graph of the solution
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree

/-- `exports_mem` for sessions that advertise inactive routes: a router sends the export of
each of its best paths. -/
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

theorem mem_setIfInBounds_self' {acc : Array Route} {i : Nat} {a : Route} (h : i < acc.size) :
    a ∈ acc.setIfInBounds i a := by
  have hs : i < (acc.setIfInBounds i a).size := by simpa using h
  have := Array.getElem_mem hs
  rwa [Array.getElem_setIfInBounds_self] at this

/-- `localBest` keeps a route for the network of each route it is given. -/
theorem localBest_net (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' : x ∈ rs.toList := Array.mem_toList_iff.mpr hx
  -- Invariant: every network seen so far, and every network of the accumulator, stays.
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ z, (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) →
        ∃ y ∈ l.foldl (fun acc r =>
          let mech := (r.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == r.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push r
          | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = z.network) from
    h rs.toList #[] x (Or.inl hx')
  intro l
  induction l with
  | nil =>
    intro acc z hz
    simp only [List.not_mem_nil, false_or] at hz
    simpa using hz
  | cons a as ih =>
    intro acc z hz
    simp only [List.foldl_cons]
    apply ih
    -- One step keeps the networks of `acc` and adds `a`'s.
    have step : ∀ w, (w = a ∨ ∃ y ∈ acc, y.network = w.network) →
        ∃ y ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
          y.network = w.network := by
      intro w hw
      simp only []
      split
      · rcases hw with rfl | ⟨y, hy, hyw⟩
        · exact ⟨w, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyw⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · -- `a` replaces `acc[i]`, which has its network.
          rcases hw with rfl | ⟨y, hy, hyw⟩
          · refine ⟨w, ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact mem_setIfInBounds_self' hlt
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hpi.1.symm.trans hyw⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact mem_setIfInBounds_self' hlt
            · refine ⟨acc[j], ?_, hyw⟩
              simp only [Array.set!_eq_setIfInBounds]
              have : (acc.setIfInBounds i a)[j]'(by simpa using hj) = acc[j] := by
                exact Array.getElem_setIfInBounds_ne hj hij
              rw [← this]
              exact Array.getElem_mem _
        · rcases hw with rfl | ⟨y, hy, hyw⟩
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact ⟨y, hy, hyw⟩
    rcases hz with hz | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (step z (Or.inl rfl))
      · exact Or.inl hz
    · exact Or.inr (step z (Or.inr ⟨y, hy, hyz⟩))

end FatTree.Irregular.K12.Sol
