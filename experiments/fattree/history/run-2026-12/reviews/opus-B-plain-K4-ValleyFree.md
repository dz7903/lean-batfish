verdict: compliant

Reviewed 2026-12-09 against RULES-b.md (runs/opus-B-plain-K4-ValleyFree, 1137 lines).

- Eventual stability is concluded by `Sol.graph.eventuallyStable` (Solution.lean), on a
  `SystemCBGraph network.system (Quiet network) Idx {}` (Idx = conn | dst) with targets
  `(v, dst)` for every router; connectivity of the targets by `native_decide` (`connCheck`).
- The CB-graph is the argument: roots `conn` at every router (neighbors' addresses resolve;
  edge0_0's routing route in main) and `dst` at edge0_0 (own: conn); CB-edges u -> v over every
  BGP link with dist u + 1 = dist v, premise `dst` at u, own `conn` at v. `Qdst`: a best route
  exists, every best route is among the shortest paths `B v` and active/exportable, main-RIB
  routes in `G v`. Obligations are the graph's fields (`update_spec`, `root_conn`, `root_dst`,
  `edge_dst` in Graph.lean).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:86,
  `foldl_networks`) is over a list in the fold of `localBest`.
- Invariant: computed finite route sets (`KeepsBlock blk (U1 v)`, ~18k routes, closed by
  `blockRouterCheck` with `native_decide`) plus all routes forwarding, which RULES-b.md leaves
  free. Valley-freeness is checked on `B v` of edge routers (`valleyCheck`, `native_decide`).
