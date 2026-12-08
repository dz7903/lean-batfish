import LeanBatfish
import experiments.fattree.spec.Spec

/-!
# Sampling the fat-tree properties with the declarative dynamics

    lake exe fattree-validate <export dir> <samples per failure set> [random failure sets]

Reads the export of a fat tree at run time, and runs its routing system
(`LeanBatfish.Model.Network.system`) under sampled schedules:

* with no failed link, and with failure sets of `k/2 - 1` links: chosen adversarially
  (around the destination's edge router, around the edge router farthest from it, around an
  aggregation router of the destination's pod), all single links when `k = 4`, and random
  ones;
* for each failure set, a synchronous run from empty tables with the failed links down from
  the start, and random asynchronous runs: random routers update, reading states up to
  `delay` steps old over working links and arbitrary old states (or empty tables) over
  failed links. Each asynchronous phase is followed by synchronous steps over working links
  until no router changes.

At each final state it checks the requirements of `Properties/` (R, V without failures; RF,
VF with failures), with Boolean versions of their definitions. It also checks that `k/2`
failed links (all uplinks of the destination's edge router) do break RF. Samples are
evidence that the properties hold, not proofs.
-/

open LeanBatfish LeanBatfish.Model FatTree

namespace FatTree.Validate

/-- `UpThenDown`, decided: climb as long as possible, then only descend. -/
def descends : List Nat → Bool
  | a :: b :: r => b ≤ a && descends (b :: r)
  | _ => true

def upThenDown : List Nat → Bool
  | a :: b :: r => if a ≤ b then upThenDown (b :: r) else descends (a :: b :: r)
  | _ => true

variable (N : Network)

def selected (X : Array RouterState) (i : Fin N.size) : Array Route :=
  (X.getD i.val {}).bgpBest.filter (·.network == dst)

def isEdge (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

def valleyFree (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDown l
  | none => false

/-- R: every router selects a route for the destination. -/
def reach (X : Array RouterState) : Bool :=
  (List.finRange N.size).all fun i => !(selected N X i).isEmpty

/-- Every selected route for the destination is valley-free. -/
def allValleyFree (X : Array RouterState) : Bool :=
  (List.finRange N.size).all fun i => (selected N X i).all (valleyFree N i)

/-- Every edge router selects a route for the destination. -/
def edgesReach (X : Array RouterState) : Bool :=
  (List.finRange N.size).all fun i => !isEdge N i || !(selected N X i).isEmpty

/-- One update of router `i`, reading `read k` for each router `k`. -/
def updateWith (i : Fin N.size) (read : Nat → RouterState) : RouterState :=
  N.routers[i].update N.routers read #[]

/-- Synchronous steps over working links (failed links read empty tables) until no router
changes. -/
partial def settle (failed : Nat → Nat → Bool) (X : Array RouterState) (fuel : Nat := 200) :
    Array RouterState :=
  let Y := N.routers.mapFinIdx fun i _ h =>
    updateWith N ⟨i, h⟩ fun k => if failed i k then {} else X.getD k {}
  if Y == X || fuel == 0 then X else settle failed Y (fuel - 1)

/-- A random asynchronous phase of `steps` steps from empty tables: each router updates with
probability 1/2, reading states at most `delay` steps old over working links, and any old
state or empty tables over failed links. -/
def asyncPhase (failed : Nat → Nat → Bool) (steps delay : Nat) : IO (Array RouterState) := do
  let empty : Array RouterState := Array.replicate N.size {}
  let mut hist : Array (Array RouterState) := #[empty]
  for _ in [0:steps] do
    let cur := hist.back!
    let mut next := cur
    for h : i in [0:N.size] do
      if (← IO.rand 0 1) == 0 then continue
      let mut reads : Array RouterState := #[]
      for k in [0:N.size] do
        let src ← if failed i k then IO.rand 0 hist.size
          else pure (hist.size - (← IO.rand 1 (min delay hist.size)))
        reads := reads.push (if src ≥ hist.size then {} else (hist[src]!).getD k {})
      next := next.set! i (updateWith N ⟨i, h.upper⟩ fun k => reads.getD k {})
    hist := hist.push next
    if hist.size > 4 * delay + 2 then hist := hist.eraseIdx! 0
  pure hist.back!

def hostName (i : Nat) : String := if h : i < N.size then hostOf N ⟨i, h⟩ else "?"

def hostIndex (h : String) : Option Nat :=
  (List.finRange N.size).find? (hostOf N · == h) |>.map (·.val)

/-- The links of router `i`, as pairs of router indices. -/
def linksOf (i : Nat) : List (Nat × Nat) :=
  if h : i < N.size then (N.routers[i].bgpLinks.toList.map fun l => (i, l.sender)) else []

def allLinks : List (Nat × Nat) :=
  (List.range N.size).flatMap fun i => (linksOf N i).filter fun (a, b) => a < b

end FatTree.Validate

open FatTree.Validate in
def main (args : List String) : IO UInt32 := do
  let (dir, samples, randomSets) ← match args with
    | [d, s] => pure (d, s.toNat!, 0)
    | [d, s, r] => pure (d, s.toNat!, r.toNat!)
    | _ => throw <| .userError "usage: fattree-validate <export dir> <samples> [random sets]"
  let snap ← match ← Decode.snapshot dir with
    | .ok s => pure s
    | .error _ => throw <| .userError s!"{dir}: cannot read the snapshot"
  let N := Network.ofSnapshot snap
  let cores := (List.finRange N.size).filter fun i => tier (hostOf N i) == some 2
  let h := Nat.sqrt cores.length
  let k := 2 * h
  let f := h - 1
  IO.println s!"{dir}: {N.size} routers, k = {k}, failures up to {f}"
  let some d := hostIndex N "edge0_0" | throw <| .userError "no edge0_0"
  let some a00 := hostIndex N "aggr0_0" | throw <| .userError "no aggr0_0"
  let some far := hostIndex N s!"edge{k-1}_{h-1}" | throw <| .userError "no far edge"
  let links := allLinks N
  let norm (l : Nat × Nat) := if l.1 < l.2 then l else (l.2, l.1)
  -- Failure sets: none, adversarial, (k = 4) every single link, random.
  let mut sets : List (String × List (Nat × Nat)) := [("none", [])]
  sets := sets ++ [("uplinks of edge0_0", ((linksOf N d).take f).map norm),
                   (s!"uplinks of edge{k-1}_{h-1}", ((linksOf N far).take f).map norm),
                   ("links of aggr0_0", ((linksOf N a00).take f).map norm)]
  if f == 1 then
    sets := sets ++ links.map fun l => (s!"link {hostName N l.1}-{hostName N l.2}", [l])
  for n in [0:randomSets] do
    let mut F : List (Nat × Nat) := []
    while F.length < f do
      let l := links[← IO.rand 0 (links.length - 1)]!
      if !F.contains l then F := l :: F
    sets := sets ++ [(s!"random {n}", F)]
  let mut bad := 0
  let mut runs := 0
  for (name, F) in sets do
    let failed (i j : Nat) : Bool := F.contains (norm (i, j))
    let check (X : Array RouterState) : Bool :=
      if F.isEmpty then reach N X && allValleyFree N X else edgesReach N X && allValleyFree N X
    let sync := settle N failed (Array.replicate N.size {})
    let mut ok := check sync
    runs := runs + 1
    for _ in [0:samples] do
      let X ← asyncPhase N failed (4 * k) 3
      ok := ok && check (settle N failed X)
      runs := runs + 1
    unless ok do
      bad := bad + 1
      IO.println s!"VIOLATION with failures {name}: {F.map fun (a, b) => (hostName N a, hostName N b)}"
  -- k/2 failures: all uplinks of edge0_0 cut it off.
  let cut := (linksOf N d).map norm
  let Xcut := settle N (fun i j => cut.contains (norm (i, j))) (Array.replicate N.size {})
  let tight := !edgesReach N Xcut
  IO.println s!"{sets.length} failure sets, {runs} runs, {bad} with violations; \
    all {cut.length} uplinks of edge0_0 down breaks RF: {tight}"
  return if bad == 0 && tight then 0 else 1
