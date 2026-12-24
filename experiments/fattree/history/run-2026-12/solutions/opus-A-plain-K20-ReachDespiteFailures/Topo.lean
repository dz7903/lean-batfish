import experiments.fattree.runs.trial.Checks

/-! The paths from `edge0_0` to each edge router, decided by evaluation. -/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

/-- The AS of router `r`. -/
def asOfR (N : Network) (r : Nat) : Nat :=
  ((N.routers[r]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The group of an aggregation router (its index in its pod) or of a core (its aggregation
routers' index). -/
def idx (N : Network) (r : Nat) : Option Nat :=
  let a := asOfR N r
  if 4200100000 ≤ a ∧ a < 4200100100 then some ((a - 4200100000) / 10)
  else if 4200000000 ≤ a ∧ a < 4200020000 ∧ (a % 1000) / 100 = 1 then some (a % 1000 - 100)
  else none

/-- The label of the link between `a` and `b`: the group of the aggregation router or core on it.
The 10 paths to an edge router have different labels. -/
def lab (N : Network) (a b : Nat) : Nat :=
  match idx N a with
  | some i => i
  | none => (idx N b).getD 100

def idxOf (N : Network) (host : String) : Nat := ((N.find? host).map (·.val)).getD 0

/-- The `j`-th shortest path from `edge0_0` to edge router `e`. -/
def pathOf (N : Network) (e j : Nat) : List Nat :=
  let p := (asOfR N e - 4200000000) / 1000
  if e = 300 then [300]
  else if p = 0 then [300, idxOf N s!"aggr0_{j}", e]
  else [300, idxOf N s!"aggr0_{j}", idxOf N s!"core{10 * j}", idxOf N s!"aggr{p}_{j}", e]

def linkB (N : Network) (a b : Nat) : Bool :=
  match N.routers[b]? with
  | some r => r.bgpLinks.any (·.sender == a)
  | none => false

def stepB (N : Network) (j a b : Nat) : Bool :=
  linkB N a b && D N b == D N a + 1 && lab N a b == j && lab N b a == j && decide (b < N.size) &&
    decide (a < N.size)

def chainB (N : Network) (j : Nat) : List Nat → Bool
  | a :: b :: rest => stepB N j a b && chainB N j (b :: rest)
  | _ => true

def pathOkAt (N : Network) (e : Nat) : Bool :=
  (match N.routers[e]? with
    | some r => FatTree.tier r.config.hostname != some 0
    | none => true) ||
  (List.range 10).all fun j =>
    let P := pathOf N e j
    P.head? == some 300 && P.getLast? == some e && chainB N j P

def pathsOkB (N : Network) : Bool := (List.range N.size).all (pathOkAt N)

def noSelfAt (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | some r => r.bgpLinks.all (·.sender != i)
  | none => true

def noSelfB (N : Network) : Bool := (List.range N.size).all (noSelfAt N)

set_option maxRecDepth 100000 in
theorem pathsOk : pathsOkB network = true := by native_decide

set_option maxRecDepth 100000 in
theorem noSelf : noSelfB network = true := by native_decide

end FatTree.Plain.K20.Proof
