import experiments.fattree.runs.trial.Facts
import experiments.fattree.spec.Properties.ValleyFree

/-!
# The routes of the interfaces are valley-free

A route of router `v`'s interface has one of finitely many renderings (`pathsOf v`). Each is the
rendering of a path of single ASes, which `render_inj` recovers from it, and the tiers along that
path climb and then descend. Checked on the strings and the AS numbers of the topology, by
`native_decide`.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The renderings of the routes of `v`'s interface. -/
def pathsOf (v : Nat) : List String :=
  if (ifaceOf v).1 = 1 then [""] else (ifaceOf v).2

/-- The AS numbers of a rendering. -/
def parsePath (s : String) : Option (List Nat) :=
  if s = "" then some [] else (s.splitOn " ").mapM String.toNat?

/-- `pathTiers`, as a function of the AS path. -/
def tiersOf (N : Network) (i : Fin N.size) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs N a
    | _, _ => none
  let t ← tier (hostOf N i)
  pure (ts ++ [t])

theorem pathTiers_eq (N : Network) (i : Fin N.size) (r : Route) :
    pathTiers N i r = tiersOf N i r.asPath := rfl

def upThenDownB (ts : List Nat) : Bool :=
  (List.range (ts.length + 1)).any fun k =>
    decide ((ts.take k).Pairwise (· ≤ ·)) && decide ((ts.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {ts : List Nat} (h : upThenDownB ts = true) : UpThenDown ts := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨ts.take k, ts.drop k, (List.take_append_drop k ts).symm, h1, h2⟩

/-- The check of one rendering at router `i`. -/
def vfString (i : Fin network.size) (s : String) : Bool :=
  match parsePath s with
  | some l => (singles l).render == s &&
    (match tiersOf network i (singles l) with
      | some ts => upThenDownB ts
      | none => false)
  | none => false

theorem vf_ok : (List.finRange network.size).all (fun i => (pathsOf i).all (vfString i)) = true := by
  native_decide

theorem valleyFree_of (i : Fin network.size) {r : Route} (hr : r.asPath.render ∈ pathsOf i) :
    FatTree.ValleyFree network i r := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp vf_ok i (List.mem_finRange i)) _ hr
  unfold vfString at h
  split at h
  · rename_i l _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hs, ht⟩ := h
    have hp : r.asPath = singles l := render_inj hs.symm
    split at ht
    · rename_i ts hts
      exact ⟨ts, by rw [pathTiers_eq, hp, hts], upThenDown_of ht⟩
    · cases ht
  · cases h

end FatTree.Open.K12.Trial
