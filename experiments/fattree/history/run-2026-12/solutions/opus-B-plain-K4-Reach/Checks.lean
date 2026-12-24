import experiments.fattree.runs.trial.Data

/-!
# The computed checks, evaluated

Each check of `Data.lean` holds of the network, by `native_decide`, and the CB-graph's roots
and edges connect every router's `route` predicate.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem routerOk_all' : (List.finRange network.size).all (fun i => routerOk i.val) = true := by
  native_decide

theorem routerOk_all (i : Fin network.size) : routerOk i.val = true := by
  have := routerOk_all'
  simp only [List.all_eq_true] at this
  exact this i (List.mem_finRange i)

theorem edgeOk_all' :
    (List.finRange network.size).all (fun i => i.val == org || edgeOk i.val) = true := by
  native_decide

theorem edgeOk_all (i : Fin network.size) (h : i.val ≠ org) : edgeOk i.val = true := by
  have := edgeOk_all'
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  rcases this i (List.mem_finRange i) with h' | h'
  · exact absurd h' h
  · exact h'

theorem originOk_true : originOk = true := by native_decide

/-! ## The CB-graph's roots and edges -/

/-- Every router reaches `base` (false) by itself; the origin reaches `route` (true) from its
`base`. -/
def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := false }) ++
  ((List.finRange network.size).filter (·.val == org)).map
    (fun v => { router := v, own := [false], concl := true })

/-- Every router other than the origin reaches `route` from its parent's `route` and its own
`base`. -/
def edges : List (Edge network.size Bool) :=
  (List.finRange network.size).filterMap fun v =>
    if v.val = org then none
    else if h : parent v.val < network.size then
      some { src := ⟨parent v.val, h⟩, prem := true, dst := v, own := [false], concl := true }
    else none

theorem connected_all' :
    (List.finRange network.size).all (fun v => connected roots edges v true) = true := by
  native_decide

theorem connected_all (v : Fin network.size) : Connected roots edges v true := by
  have := connected_all'
  simp only [List.all_eq_true] at this
  exact Connected.of_connected (this v (List.mem_finRange v))

end FatTree.Plain.K4.Sol
