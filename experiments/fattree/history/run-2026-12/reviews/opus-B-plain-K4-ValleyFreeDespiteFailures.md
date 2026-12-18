verdict: compliant

Reviewed 2026-12-09 against RULES-b.md (runs/opus-B-plain-K4-ValleyFreeDespiteFailures, 1088 lines).

- Eventual stability under the failed link is concluded by `graph.eventuallyStable_chains`
  (Solution.lean) with k = 1, on a `SystemCBGraph network.system (Quiet network) Pr {}`
  (Pr = conn | best); targets `(i, best)` for every edge router, each with two link-disjoint
  chains (`findChains`, checked by `chainsOk` with `native_decide`). The failures are handled by
  the CB-graph's chains; the remaining goal only relates `bothWays F` to the links of `F`.
- The CB-graph is the argument: roots `conn` at every router and `best` at edge0_0 (own: conn);
  CB-edges u -> v where `edgeCheck u v` (dist v = dist u + 1, a BGP link from u, u's routes
  in `U u` are imported short at v), premise `best` at u, own `conn` at v. `best`: a selected
  route of AS-path length <= dist(v), exported, and all best/main BGP routes that short.
  Obligations are the graph's fields (`inv_step`, `conn_update`, `origin_update`,
  `edge_update` in Graph.lean).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:108) is over a
  list in the fold of `localBest`.
- Invariant: computed finite route sets (`KeepsBlock` with `U`, ~36k routes, closed by
  `blockCheck` with `native_decide`), which RULES-b.md leaves free. Valley-freeness of short
  routes at edge routers by `finalCheck` (`native_decide`).
