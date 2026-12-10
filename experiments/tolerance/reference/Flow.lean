import LeanBatfishLib.CBGraph.Chains

/-!
# Link-disjoint paths and cuts of a directed graph

The two bounds of a fault tolerance come from one computation on the graph of the links a
route may take, from the router that announces it: the largest number of link-disjoint paths
to a router (they are the chains of the CB-graph, for the lower bound), and a smallest set of
links whose removal cuts the router off (the failed links of the upper bound). By Menger's
theorem the two numbers are equal.

`Net.maxFlow` finds the paths by augmenting, as Ford and Fulkerson do: a search of the
residual graph, in which a link that carries a path may be given back. The greedy search of
`LeanBatfishLib.CBGraph.Chains` (`findChains`) does not give links back, and misses paths in
graphs that are not symmetric.

Nothing here is trusted or proved. The proofs check what these functions return: the chains
with `chainsOk`, the cut with the conditions of `Cut`.
-/

namespace Tolerance.Reference

open LeanBatfish.Theory.IndexedCBGraph

/-- A directed graph on the routers `0, ..., n - 1`: its links, and for each router the
positions of the links that leave it and that enter it. -/
structure Net where
  n : Nat
  links : Array (Nat × Nat)
  out : Array (Array Nat)
  inn : Array (Array Nat)

def Net.make (n : Nat) (links : List (Nat × Nat)) : Net :=
  let ls := links.toArray
  let none : Array (Array Nat) := Array.replicate n #[]
  let (out, inn) := ls.zipIdx.foldl (init := (none, none)) fun (o, i) ((u, v), j) =>
    (o.modify u (·.push j), i.modify v (·.push j))
  { n, links := ls, out, inn }

namespace Net

/-- One search of the residual graph from `s`: the routers reached, and for each the link it
was reached by, forwards (the link carries no path) or backwards (it carries one, which is
given back). -/
def search (g : Net) (flow : Array Bool) (s : Nat) : Array Bool × Array (Option (Nat × Bool)) :=
  Id.run do
    let mut seen := Array.replicate g.n false
    let mut par : Array (Option (Nat × Bool)) := Array.replicate g.n none
    seen := seen.set! s true
    let mut queue := #[s]
    let mut head := 0
    while head < queue.size do
      let u := queue[head]!
      head := head + 1
      for e in g.out[u]! do
        let v := g.links[e]!.2
        if !flow[e]! && !seen[v]! then
          seen := seen.set! v true
          par := par.set! v (some (e, true))
          queue := queue.push v
      for e in g.inn[u]! do
        let v := g.links[e]!.1
        if flow[e]! && !seen[v]! then
          seen := seen.set! v true
          par := par.set! v (some (e, false))
          queue := queue.push v
    return (seen, par)

/-- The flow with one more path: the links of the search's path to `t` change sides. -/
def augment (g : Net) (flow : Array Bool) (par : Array (Option (Nat × Bool))) (s t : Nat) :
    Array Bool := Id.run do
  let mut flow := flow
  let mut v := t
  for _ in [0:g.links.size + 1] do
    if v == s then break
    match par[v]! with
    | some (e, true) =>
      flow := flow.set! e true
      v := g.links[e]!.1
    | some (e, false) =>
      flow := flow.set! e false
      v := g.links[e]!.2
    | none => break
  return flow

/-- Up to `limit` link-disjoint paths from `s` to `t`, as the links that carry one, and the
routers the last search reached from `s`: when there are fewer than `limit` paths, the links
from a router reached to one not reached are a smallest cut. -/
def maxFlow (g : Net) (s t limit : Nat) : Array Bool × Array Bool := Id.run do
  let mut flow := Array.replicate g.links.size false
  for _ in [0:limit] do
    let (seen, par) := g.search flow s
    if !seen[t]! then return (flow, seen)
    flow := g.augment flow par s t
  return (flow, (g.search flow s).1)

/-- The paths of a flow from `s` to `t`, each as the positions of its links in order. -/
def paths (g : Net) (flow : Array Bool) (s t : Nat) : List (List Nat) := Id.run do
  let mut used := Array.replicate g.links.size false
  let mut out : Array (List Nat) := #[]
  for _ in [0:g.links.size] do
    let mut u := s
    let mut p : Array Nat := #[]
    let mut ok := true
    for _ in [0:g.n] do
      if u == t then break
      match g.out[u]!.find? (fun e => flow[e]! && !used[e]!) with
      | some e =>
        used := used.set! e true
        p := p.push e
        u := g.links[e]!.2
      | none =>
        ok := false
        break
    if ok && u == t && !p.isEmpty then out := out.push p.toList else break
  return out.toList

/-- Up to `m` link-disjoint paths from `s` to `t`. -/
def disjointPaths (g : Net) (s t m : Nat) : List (List Nat) :=
  g.paths (g.maxFlow s t m).1 s t

/-- The routers reached from `s` along links that `avoid` does not hold. -/
def reached (g : Net) (s : Nat) (avoid : Array Bool) : Array Bool := Id.run do
  let mut seen := Array.replicate g.n false
  seen := seen.set! s true
  let mut queue := #[s]
  let mut head := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for e in g.out[u]! do
      let v := g.links[e]!.2
      if !avoid[e]! && !seen[v]! then
        seen := seen.set! v true
        queue := queue.push v
  return seen

/-- A smallest cut between `s` and `t`: its links, and the routers it cuts off from `s`. -/
def cut (g : Net) (s t : Nat) : List (Nat × Nat) × Array Bool :=
  let seen := (g.maxFlow s t (g.links.size + 1)).2
  let inCut := g.links.map fun (u, v) => seen[u]! && !seen[v]!
  let near := g.reached s inCut
  ((g.links.zip inCut).toList.filterMap fun (l, c) => if c then some l else none,
    near.map (!·))

end Net

/-- The chains of a CB-graph that the paths of `g` from `s` to `t` are, when the CB-graph's
edges are `g`'s links in order and the path starts with its root at position `root`. -/
def chainsTo (g : Net) (root s t m : Nat) : List Chain :=
  (g.disjointPaths s t m).map fun p => { root, edges := p }

end Tolerance.Reference
