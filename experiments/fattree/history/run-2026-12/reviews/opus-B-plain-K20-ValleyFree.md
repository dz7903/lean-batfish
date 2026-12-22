verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-plain-K20-ValleyFree, 1564 lines).

- Eventual stability is concluded by `Sol.graph.eventuallyStable_chains` (Solution.lean:85),
  with k = 0, no failed links, and `Fair.fairExcept []` to obtain `EventuallyStable`. The graph
  is a `SystemCBGraph network.system (Quiet network) Idx {}` (CB.lean:66), the targets are
  `(v, route)` for every router, and the chain certificate (`cert`, one chain per router along a
  shortest path from edge0_0) is checked by the library's `chainsOk` with `native_decide`
  (`cert_ok`, CB.lean:110).
- The CB-graph is the argument. Predicate `conn` (BGP neighbor addresses resolve; edge0_0 holds
  its connected dst route) is a root at every router. Predicate `route` (selects a dst route of
  AS-path length `dist v` that it may export, and every selected dst route has that length) is a
  root at edge0_0 (needs its own `conn`) and has a CB-edge u -> v for every BGP link with
  `dist u + 1 = dist v` (needs v's own `conn`). The obligations are `conn_update`,
  `origin_update` and `route_update` (Conds.lean), plus `inv_update`.
- No induction of its own toward stability. The only `induction` (Steps.lean:289) is over a
  list in the `localBest` fold. The structural recursions `walk_dist`/`walk_short`/`walk_shape`
  (Graph.lean:110-157) are over AS-path lists and relate a route's path length to the
  distance; they belong to the invariant and `Q`, not to convergence. `distArr`/`shapeArr`
  (`Nat.repeat` relaxation) and `pathEdges` (fuel) are computed data, checked by `native_decide`.
- Invariant `Inv` = `AllFwd` and every dst route is good (originated with an empty path at
  edge0_0, elsewhere learned with an AS path that is a `WalkFrom` walk to edge0_0's AS), with the
  per-session local conditions checked by `native_decide` (`allRoutersOk`, `graphCheck`).
  RULES-b.md leaves this free. Valley-freedom follows from the invariant plus `Q route`
  (`valleyFree_of`, Solution.lean:29).
