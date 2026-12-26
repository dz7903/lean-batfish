import experiments.fattree.runs.trial.Checks

/-!
# Branches of edge routers, computed

For a tenant set `S`, a link `u → v` is *open* (`openB`) when the model of route maps
(`linkRun`) says that a route for `p` held by `u` (communities `bitsFor` of `u`'s tier),
exported over the session and imported by `v`, is accepted. A core is *fed* (`fedB`) when the
model says that its import policy from the WAN accepts an announcement for `S`.

`branchesFor` finds, for an edge router `e`, aggregation routers `a` with `a → e` open, each
with a fed core `c` with `c → a` open; `certB` checks that every edge router has four of them,
with pairwise different routers, for each of the 36 tenant sets.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

def isCoreB (N : Network) (i : Fin N.size) : Bool := tier (hostOf N i) == some 2
def isAggrB (N : Network) (i : Fin N.size) : Bool := tier (hostOf N i) == some 1
def isEdgeB (N : Network) (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

def openB (N : Network) (S : List Nat) (u v : Fin N.size) : Bool :=
  N.routers[v].bgpLinks.any fun l => l.sender == u.val &&
    match linkRun N v l (bitsFor (tierOf N u) S) with
    | some (some _) => true
    | _ => false

def fedB (N : Network) (S : List Nat) (c : Fin N.size) : Bool :=
  !N.routers[c].externalPeers.isEmpty &&
  N.routers[c].externalPeers.all fun (_, s) =>
    match runPol N.routers[c].config s.localEnd.af.importPolicy (S.map tenantTag) with
    | some (acc, _) => acc
    | none => false

/-- The routers `v` reads over BGP. -/
def senders (N : Network) (v : Fin N.size) : List (Fin N.size) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then some ⟨l.sender, h⟩ else none

def branchesFor (N : Network) (S : List Nat) (e : Fin N.size) : List (Fin N.size × Fin N.size) :=
  ((senders N e).filterMap fun a =>
    if isAggrB N a && openB N S a e then
      ((senders N a).find? fun c => isCoreB N c && fedB N S c && openB N S c a).map (a, ·)
    else none).take 4

def validB (N : Network) (S : List Nat) (e : Fin N.size) (l : List (Fin N.size × Fin N.size)) :
    Bool :=
  l.length == 4 &&
  l.all (fun (a, c) => isCoreB N c && fedB N S c && openB N S c a && openB N S a e &&
    a != e && c != e) &&
  (l.map (·.1)).Nodup && (l.map (·.2)).Nodup &&
  l.all (fun (a, _) => l.all fun (_, c) => a != c)

def certB (N : Network) : Bool :=
  tenantSets.all fun S => (List.finRange N.size).all fun e =>
    !isEdgeB N e || validB N S e (branchesFor N S e)

def noSelfB (N : Network) : Bool :=
  (List.finRange N.size).all fun i => N.routers[i].bgpLinks.all (·.sender != i.val)

end FatTreeProof
