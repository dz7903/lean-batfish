import experiments.fattree.runs.trial.Defs

/-!
# Computing the parameters of the proof

Breadth-first distances from the origin over the BGP sessions, the parent of each router on a
shortest path, and the distances of ASes. Nothing here is trusted: the checks of
`FatTree.PlainReach.allChecks` are what the proof relies on.
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model

/-- A large distance, for unknown routers and ASes. -/
def far : Nat := 1000000

/-- Breadth-first distances from `o` over the sessions (a router reads its senders), and the
parent of each router. -/
def bfs (N : Network) (o : Nat) : Array Nat × Array Nat := Id.run do
  -- Who reads router `u`: the routers with a session from `u`.
  let mut readers : Array (Array Nat) := Array.replicate N.size #[]
  for i in [0:N.size] do
    for l in (N.routers[i]!).bgpLinks do
      if l.sender < N.size then
        readers := readers.modify l.sender (·.push i)
  let mut dist : Array Nat := Array.replicate N.size far
  let mut parent : Array Nat := Array.replicate N.size o
  dist := dist.set! o 0
  let mut queue : Array Nat := #[o]
  let mut head := 0
  for _ in [0:N.size + 1] do
    if h : head < queue.size then
      let u := queue[head]
      head := head + 1
      for v in readers[u]! do
        if dist[v]! == far then
          dist := dist.set! v (dist[u]! + 1)
          parent := parent.set! v u
          queue := queue.push v
  return (dist, parent)

/-- The parameters, for the origin with hostname `host`. -/
def params (N : Network) (host : String) : Params :=
  let o := (N.routers.findIdx? (·.config.hostname == host)).getD 0
  let r := N.routers[o]!
  let oRoute := (r.base.find? (·.network == dst)).getD default
  let asO := ((r.bgpLinks[0]?).map (·.session.localAs)).getD 0
  let (dist, parent) := bfs N o
  let asMap : Std.HashMap Nat Nat := (List.range N.size).foldl (init := {}) fun m i =>
    match (N.routers[i]!).bgpLinks[0]? with
    | some l => m.insert l.session.localAs dist[i]!
    | none => m
  { o, oRoute, asO, dist := fun i => dist.getD i far, asDist := fun a => asMap.getD a far
    parent := fun i => parent.getD i o }

end FatTree.PlainReach
