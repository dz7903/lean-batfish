import experiments.fattree.runs.trial.Iface
import experiments.fattree.runs.trial.Parse

/-!
# Valley-free routes from the interfaces

A route of a router's interface has one of a few renderings, each the rendering of a path of
ASes of the fabric (`eq_of_render`); the tiers along each path first climb and then descend,
which `ifaceOk` checks by computation on the AS numbers and the topology, no route involved.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model FatTree

/-- `UpThenDown`, by computation: some split of the list climbs, then descends. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k l).symm, h1, h2⟩

/-- The tiers along the path of single ASes `l` at router `i`, as `pathTiers` reads them. -/
def tiersOf (i : Fin network.size) (l : List Nat) : Option (List Nat) := do
  let ts ← l.reverse.mapM (tierOfAs network)
  let t ← tier (hostOf network i)
  pure (ts ++ [t])

theorem pathTiers_eq {i : Fin network.size} {r : Route} {l : List Nat}
    (h : r.asPath = (l.map AsSet.single).toArray) : pathTiers network i r = tiersOf i l := by
  unfold pathTiers tiersOf
  rw [h, List.toList_toArray]
  congr 1
  rw [← List.map_reverse]
  induction l.reverse with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, AsSet.single, ih]

/-- The path of single ASes `l` at router `i` is valley-free, by computation. -/
def vfNats (i : Fin network.size) (l : List Nat) : Bool :=
  match tiersOf i l with
  | some ts => upThenDownB ts
  | none => false

/-- The AS numbers of a rendering. -/
def parseNats (s : String) : List Nat :=
  (s.splitOn " ").map fun t => t.toNat?.getD 0

/-- Every rendering of `strs` is the rendering of a valley-free path at router `i`. -/
def strsOk (i : Fin network.size) (strs : List String) : Bool :=
  strs.all fun s => renderNats (parseNats s) == s && !(parseNats s).isEmpty && vfNats i (parseNats s)

theorem valleyFree_of_render {i : Fin network.size} {r : Route} {l : List Nat}
    (h : r.asPath.render = renderNats l) (hl : l ≠ []) (hv : vfNats i l = true) :
    ValleyFree network i r := by
  have hp : r.asPath = (l.map AsSet.single).toArray := by
    have := eq_of_render l r.asPath.toList hl (by simpa using h)
    rw [← this]
  unfold vfNats at hv
  split at hv
  · rename_i ts hts
    exact ⟨ts, by rw [pathTiers_eq hp, hts], upThenDown_of hv⟩
  · cases hv

theorem valleyFree_of_anyEq {i : Fin network.size} {r : Route} :
    ∀ {strs : List String}, strsOk i strs = true → AnyEq r.asPath.render strs →
      ValleyFree network i r
  | [], _, h => h.elim
  | s :: strs, hok, h => by
    simp only [strsOk, List.all_cons, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    rcases h with h | h
    · refine valleyFree_of_render (h.trans hok.1.1.1.symm) ?_ hok.1.2
      intro he; rw [he] at hok; exact absurd hok.1.1.2 (by simp)
    · exact valleyFree_of_anyEq (by simpa [strsOk] using hok.2) h

/-- The renderings each router's interface allows. -/
def strsOf : Role → List String
  | .origin => [""]
  | .aggr0 _ => ["4200000200"]
  | .edge0 => edge0Strs
  | .core c => coreStrs c
  | .aggrP i => aggrPStrs i
  | .edgeP p => edgePStrs p

theorem anyEq_of_iface {ρ : Role} {r : Route} (h : Iface ρ r) : AnyEq r.asPath.render (strsOf ρ) := by
  cases ρ <;> simp only [Iface, strsOf, AnyEq, or_false] at h ⊢
  all_goals first | exact h.1 | exact h

/-- The check, for every router. -/
def allStrsOk : Bool := (List.finRange network.size).all fun i =>
  if roleOf i.val = .origin then vfNats i [] else strsOk i (strsOf (roleOf i.val))

set_option maxRecDepth 1000000 in
theorem valleyFree_of_iface (hall : allStrsOk = true) (i : Fin network.size) {r : Route}
    (h : Iface (roleOf i.val) r) : ValleyFree network i r := by
  unfold allStrsOk at hall
  have hall2 := List.all_eq_true.mp hall
  have hi : i ∈ List.finRange network.size := List.mem_finRange i
  have h2 := hall2 i hi
  split at h2
  · rename_i ho
    rw [ho] at h
    have he : r.asPath = (([] : List Nat).map AsSet.single).toArray :=
      (AsPath.render_eq_empty_iff _).mp h.1
    unfold vfNats at h2
    split at h2
    · rename_i ts hts
      exact ⟨ts, by rw [pathTiers_eq he, hts], upThenDown_of h2⟩
    · cases h2
  · exact valleyFree_of_anyEq h2 (anyEq_of_iface h)

end FatTree.Guarded.K12.Trial
