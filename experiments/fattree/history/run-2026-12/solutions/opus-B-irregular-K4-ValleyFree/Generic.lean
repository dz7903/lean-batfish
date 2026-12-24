import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Generic facts used by the CB-graph proof

* `exports_mem_keep`: `exports_mem` for any best path the export keeps, not only active ones
  (a locally originated route is sent from the BGP RIB, without being active).
* `localBest_network`: locally originated routes keep a route of each network.
* `upThenDownB`: a check of `UpThenDown`.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path that the
export keeps. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · have hk : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp only [hk, he, bind, Except.bind, pure, Except.pure, ite_true]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The step of `localBest`. -/
theorem localBest_step_network (p : BgpProcess) :
    ∀ (l : List Route) (acc : Array Route) (n : Prefix),
      ((∃ y ∈ acc, y.network = n) ∨ (∃ x ∈ l, x.network = n)) →
      ∃ y ∈ l.foldl (fun acc r =>
          let mech := (r.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == r.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push r
          | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = n := by
  intro l
  induction l with
  | nil =>
    intro acc n h
    rcases h with h | ⟨x, hx, _⟩
    · exact h
    · cases hx
  | cons a as ih =>
    intro acc n h
    simp only [List.foldl_cons]
    apply ih
    rcases h with ⟨y, hy, hyn⟩ | ⟨x, hx, hxn⟩
    · -- A witness in `acc` stays, or is replaced by a route of the same network.
      left
      split
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        split
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
          by_cases hij : i = j
          · subst hij
            have hm := Array.findIdx?_eq_some_iff_getElem.mp hi
            obtain ⟨hlt, hpi, _⟩ := hm
            simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            refine ⟨a, ?_, by rw [← hyn, hpi.1]⟩
            try simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hj, by simp⟩
          · refine ⟨acc[j], ?_, hyn⟩
            try simp only [Array.set!_eq_setIfInBounds]
            refine Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
            rw [Array.getElem_setIfInBounds]; simp [hij]; exact hj
        · exact ⟨y, hy, hyn⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · -- The route `a` itself, or the one it replaces, of the same network.
        left
        split
        · exact ⟨x, Array.mem_push_self, hxn⟩
        · rename_i i hi
          have hm := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨hlt, hpi, _⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          split
          · refine ⟨x, ?_, hxn⟩
            try simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
          · exact ⟨acc[i], Array.getElem_mem hlt, by rw [hpi.1, hxn]⟩
      · right; exact ⟨x, hx, hxn⟩

/-- Locally originated routes keep a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  exact localBest_step_network p rs.toList #[] x.network
    (Or.inr ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩)

end LeanBatfish.Model

namespace FatTree

/-- A check of `UpThenDown`. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, hup, hdown⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hup, hdown⟩

end FatTree
