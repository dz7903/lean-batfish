import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The converges-before graph of the fat tree with 12 pods, policy `open`

Two predicates per router (`Idx`):

* `nh`: the router's main RIB resolves the addresses of all its BGP neighbors, and holds its
  connected route for the destination if it has one. Every router reaches it in every update
  (a CB-root needing nothing).
* `route`: the router selects a BGP route for the destination among those it may send on
  (`G`). `edge0_0` reaches it from its own `nh` (a CB-root); a router reaches it from a neighbor
  in `route` over a link where every route of `G` gets through (`linkOk`), given its own `nh`
  (a CB-edge).
-/

namespace FatTree.Open.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

inductive Idx
  | nh
  | route
  deriving DecidableEq, Repr, Hashable

section
variable (N : Network)

def rootsOf (e : Nat) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .nh }) ++
  (if h : e < N.size then [{ router := ⟨e, h⟩, own := [.nh], concl := .route }] else [])

def mkEdge (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size ∧ l.sender ≠ v.val then
    some { src := ⟨l.sender, h.1⟩, prem := .route, dst := v, own := [.nh], concl := .route }
  else none

def edgesOf (ok : Router → BgpLink → Bool) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    (N.routers[v].bgpLinks.toList.filter (ok N.routers[v])).filterMap (mkEdge N v)

def routersOk (check : Nat → Router → Bool) : Bool :=
  (List.finRange N.size).all fun i => check i.val N.routers[i]


def cbRoots : List (Root N.size Idx) := rootsOf N e00

variable (Ut : Array (Array Route))

def cbEdges : List (Edge N.size Idx) := edgesOf N (linkOk N Ut)

def cert (f : Fin N.size × Idx) : List Chain := findChains (cbRoots N) (cbEdges N Ut) 1 f.1 f.2

/-- Everything checked by evaluation. -/
def allChecks : Bool :=
  N.stepCheck && routersOk N (routerCheck N Ut) &&
  decide (e00 < N.size) && originCheck (N.routers.getD e00 default) &&
  (List.finRange N.size).all (fun v =>
    chainsOk (cbRoots N) (cbEdges N Ut) 0 v .route (cert N Ut (v, .route)))

end

theorem allChecks_ok : allChecks network (Utab network) = true := by native_decide

end FatTree.Open.K12.Proof
