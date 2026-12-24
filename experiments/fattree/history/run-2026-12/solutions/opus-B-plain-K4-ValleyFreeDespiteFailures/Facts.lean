import experiments.fattree.runs.trial.Defs

/-!
# The CB-graph's roots and edges, and the facts checked by computation
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The converged predicates of a router: its main RIB resolves its neighbors' addresses
(`conn`), and it selects a shortest route for the destination (`best`). -/
inductive Pr
  | conn
  | best
  deriving DecidableEq, Repr, Hashable

theorem size_eq : network.size = 20 := by native_decide

/-- `edge0_0`, the origin. -/
def o12 : Fin network.size := ⟨origin, by rw [size_eq]; decide⟩

/-- The CB-roots: every router reaches `conn`, and the origin `best` once it has `conn`. -/
def rootsL : List (Root network.size Pr) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o12, own := [.conn], concl := .best }]

/-- The CB-edges: along each link from `u` to `v` one hop further from the origin. -/
def edgesL : List (Edge network.size Pr) :=
  (List.finRange network.size).flatMap fun v =>
    ((List.finRange network.size).filter fun u => edgeCheck u v).map fun u =>
      { src := u, prem := .best, dst := v, own := [.conn], concl := .best }

/-- The targets: `best` at every edge router. -/
def targetsL : List (Fin network.size × Pr) :=
  ((List.finRange network.size).filter fun i => tier (hostOf network i) == some 0).map (·, .best)

/-- Two link-disjoint chains to each target, found by search (checked by `chainsOk`). -/
def cert (f : Fin network.size × Pr) : List Chain := findChains rootsL edgesL 2 f.1 f.2

theorem chains_ok : targetsL.all (fun f => chainsOk rootsL edgesL 1 f.1 f.2 (cert f)) = true := by
  native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem blockCheck_ok : blockCheck = true := by native_decide

theorem routerCheck_all : (List.finRange network.size).all routerCheck = true := by native_decide

theorem learnedCheck_all : (List.finRange network.size).all learnedCheck = true := by native_decide

theorem originCheck_all : (List.finRange network.size).all originCheck = true := by native_decide

theorem finalCheck_all : (List.finRange network.size).all finalCheck = true := by native_decide

end FatTree.Plain.K4.Sol
