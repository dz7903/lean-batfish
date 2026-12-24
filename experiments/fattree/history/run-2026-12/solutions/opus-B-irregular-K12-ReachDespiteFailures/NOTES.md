# Notes: FatTree.Irregular.K12.reach_despite_failures

## Approach
A `SystemCBGraph` of `network.system` with two predicates per router:
- `conn`: the router's main RIB resolves the addresses of its connected subnets, and has a route
  for the network of every connected route (CB-root, no own predicates: every update does it).
- `dst`: the router selects a route for 10.0.0.0/24 that it exports (active in the main RIB,
  or, at edge0_0, its own redistributed route).
Invariant: every route usable for forwarding (`AllFwd`), main RIB has no non-routing route, and
the routes for 10.0.0.0/24 are among a computed list `UT v` (`KeepsBlock`, closed under
origination/export/import, checked by `blockRouterCheck`).
CB-root at edge0_0 (own `conn`) gives `dst`; CB-edges u→v (own `conn`) along every session where every
route of `UT u` exports, imports and resolves at `v` (checked by computation).
Conclusion from `SystemCBGraph.eventuallyStable_chains` with 6 link-disjoint chains per edge router
(found by `findChains`, checked by `chainsOk`).

## Log
Sat Dec 19 00:13:10 UTC 2026
- Computed `UT` (fixpoint in 6 rounds), 847 CB-edges, 6 disjoint chains for each of 72 edge routers.
- Proved generic lemmas (Helpers.lean, Graph.lean): invariant kept, `conn` root, origin root
  (selected route at edge0_0 is its redistributed one: other candidate sources are excluded by
  checks), CB-edge (export of a kept best path, import, next hop resolves, selected route active
  since it is the only route for the destination offered to the main RIB).
- `reach_of_chains` (Graph.lean) concludes with `SystemCBGraph.eventuallyStable_chains`.
Sat Dec 19 00:22:55 UTC 2026

## Status: DONE
`./check.sh trial irregular 12 ReachDespiteFailures` passes (comparator accepts, CB-graph found).
Files: Helpers.lean (selection/export lemmas), Graph.lean (generic CB-graph and theorem),
Defs.lean (computed route sets, roots/edges, chain certificates), Solution.lean (native_decide
checks and the theorem). Nothing remains.
Sanity check: the same certificates with k = 6 are refuted by native_decide (only 6 chains each).
Sat Dec 19 00:22:55 UTC 2026
