import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Lemmas about one router's update used by the CB-graph
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- Locally originated routes keep a route for every network among them. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- What the step keeps.
    have keep : ∀ (acc' : Array Route), (∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network) →
        (x = a → ∃ y' ∈ acc', y'.network = a.network) → (∃ y ∈ acc', y.network = x.network) ∨
          x ∈ as := by
      intro acc' hsub ha
      rcases h with h | ⟨y, hy, hyx⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (ha rfl)
        · exact Or.inr h
      · obtain ⟨y', hy', hn⟩ := hsub y hy
        exact Or.inl ⟨y', hy', hn.trans hyx⟩
    split
    · rcases keep (acc.push a) (fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩)
        (fun _ => ⟨a, Array.mem_push_self, rfl⟩) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = a.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact hpi.1
      split
      · rw [Array.set!_eq_setIfInBounds]
        have hsz : i < (acc.setIfInBounds i a).size := by rw [Array.size_setIfInBounds]; exact hlt
        have hai : (acc.setIfInBounds i a)[i] = a := by
          rw [Array.getElem_setIfInBounds hlt]; simp
        rcases keep (acc.setIfInBounds i a) (fun y hy => by
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              exact ⟨a, by have := Array.getElem_mem hsz; rwa [hai] at this, hnet.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              have hj' : j < (acc.setIfInBounds i a).size := by
                rw [Array.size_setIfInBounds]; exact hj
              have := Array.getElem_mem hj'
              rwa [Array.getElem_setIfInBounds hj, if_neg hij] at this)
          (fun _ => ⟨a, by have := Array.getElem_mem hsz; rwa [hai] at this, rfl⟩) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rcases keep acc (fun y hy => ⟨y, hy, rfl⟩)
          (fun _ => ⟨acc[i], Array.getElem_mem hlt, hnet⟩) with h | h
        · exact Or.inr h
        · exact Or.inl h

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB, or that it originated when it exports from its BGP RIB. -/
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
    · rcases hkeep with hact | ⟨hb, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hb, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A route redistributed into BGP is a BGP route. -/
theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

/-- A route imported over a session is a BGP route. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; split <;> simp_all; done))
  all_goals first
    | (subst h; simp; done)
    | (rename_i hproc _; subst h; rw [process_protocol hproc]; split <;> simp)

end LeanBatfish.Model

namespace FatTree

theorem upThenDown_of {l : List Nat} {k : Nat} (h1 : (l.take k).Pairwise (· ≤ ·))
    (h2 : (l.drop k).Pairwise (· ≥ ·)) : UpThenDown l :=
  ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

end FatTree
