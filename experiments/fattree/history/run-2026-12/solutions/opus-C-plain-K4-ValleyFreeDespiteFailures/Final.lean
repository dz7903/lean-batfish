import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Render

/-!
# From the converged predicates to the requirement

An edge router's selected route is a shortest one (`Conv`), in its interface (`Inv`): its AS
path renders as one of `Short v`, so it is that path (`render_inv`), whose tiers climb and then
descend (checked by computation on the topology).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The AS numbers of a rendering. -/
def parseAs (s : String) : List Nat := (s.splitOn " ").map String.toNat!

/-- `pathTiers` of a route, by its AS path. -/
def tiersOf (i : Fin network.size) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs network a
    | _, _ => none
  let t ← tier (hostOf network i)
  pure (ts ++ [t])

theorem pathTiers_eq (i : Fin network.size) (r : Route) : pathTiers network i r = tiersOf i r.asPath := rfl

/-- Whether a list of tiers climbs and then descends. -/
def utdB (ts : List Nat) : Bool :=
  (List.range (ts.length + 1)).any fun k =>
    decide ((ts.take k).Pairwise (· ≤ ·)) && decide ((ts.drop k).Pairwise (· ≥ ·))

theorem utd_of {ts : List Nat} (h : utdB ts = true) : UpThenDown ts := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k ts).symm, h1, h2⟩

/-- `tiersOf`, with the router by its index. -/
def tiersOfN (iv : Nat) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs network a
    | _, _ => none
  let t ← tier (network.routers[iv]!.config.hostname)
  pure (ts ++ [t])

theorem tiersOf_eq (i : Fin network.size) (p : AsPath) : tiersOf i p = tiersOfN i.val p := by
  simp [tiersOf, tiersOfN, hostOf, getElem!_pos network.routers i.val i.isLt]

/-- The path rendered as `s`, at router `iv`, is valley-free. -/
def vfCheck (iv : Nat) (s : String) : Bool :=
  match tiersOfN iv ((parseAs s).map AsSet.single).toArray with
  | some ts => utdB ts
  | none => false

theorem vf_of_check {i : Fin network.size} {r : Route} {s : String} (hr : r.asPath.render = s)
    (hne : parseAs s ≠ []) (hs : s = " ".intercalate ((parseAs s).map toString))
    (hc : vfCheck i.val s = true) : ValleyFree network i r := by
  have hp := render_inv hne (hr.trans hs)
  unfold ValleyFree
  rw [pathTiers_eq, hp, tiersOf_eq]
  unfold vfCheck at hc
  split at hc
  · rename_i ts hts
    exact ⟨ts, hts, utd_of hc⟩
  · cases hc

theorem edge_idx' : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → 12 ≤ i.val := by
  native_decide

theorem edge_idx (i : Fin network.size) (h : IsEdge network i) : 12 ≤ i.val := edge_idx' i h

theorem origin_tiers : tiersOf r12 #[] = some [0] := by native_decide

/-- A shortest route at an edge router is valley-free. -/
theorem valley (i : Fin network.size) (hi : 12 ≤ i.val) (r : Route) (hP : P i.val r)
    (hL : r.asPath.length = dist i.val) : ValleyFree network i r := by
  have hlt := i.isLt
  have hsz := size_eq
  by_cases h12 : i.val = 12
  · have hi' : i = r12 := Fin.ext h12
    subst hi'
    have hO : Origin r := hP
    have hp : r.asPath = #[] := (AsPath.render_eq_empty_iff _).mp hO.1
    exact ⟨[0], by rw [pathTiers_eq, hp, origin_tiers], [0], [], by simp, by simp, by simp⟩
  rw [P_of_ne h12] at hP
  obtain ⟨a, ha, -, -, -, -, -, -, -, -, hS0, -⟩ := hP
  have hpa : r.asPath = a.asPath := by simp [Route.asPath, ha]
  rw [hpa] at hL
  have hS := (hS0 hL).1
  clear hS0
  rw [← hpa] at hS
  have hcases : i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨
      i.val = 19 := by omega
  rcases hcases with h | h | h | h | h | h | h <;>
  · rw [h] at hS
    simp only [Short] at hS
    first
    | (rcases hS with h' | h' | h' | h' <;>
        exact vf_of_check h' (by native_decide) (by native_decide) (by rw [h]; native_decide))
    | (rcases hS with h' | h' <;>
        exact vf_of_check h' (by native_decide) (by native_decide) (by rw [h]; native_decide))

end FatTree.Plain.K4.Sol
