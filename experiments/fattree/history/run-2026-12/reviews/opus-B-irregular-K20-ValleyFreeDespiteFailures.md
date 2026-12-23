verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-irregular-K20-ValleyFreeDespiteFailures, 813 lines).

- Eventual stability by `(graph h).eventuallyStable_chains` with k = 9 (Graph.lean:379, `stable`)
  on `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:291); ten link-disjoint
  chains per edge router found by `findChains` (`certWith`, origin uses its root repeated) and
  checked by `chainsOk` under `native_decide` (`chains_ok`, Solution.lean:21). Failed links are
  handled by the chains; the `bothWays` side condition comes from `failed_links` via `noSelf`.
- The CB-graph is the argument: predicates `conn` (next hops of v's sessions resolve and base
  routes are in main) and `reach` (a non-connected best BGP dst route that v keeps for export).
  Roots: `conn` at every router, `reach` at edge0_0 with own `[conn]`. Edges: `reach u -> reach v`
  with own `[conn]` over every BGP link u -> v (v not the origin) whose export/import passes every
  dst route of `U u` with a resolving next hop (`linkGood`, 3919 edges per NOTES); targets
  `reach` at the edge routers. Obligations `root_conn`, `root_reach`, `edge_reach`, `keeps_step`
  (Graph.lean), proved generically for any network passing `allChecks`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:34,
  `foldl_network`) is over a folded list; `uIter 7` is the bounded closure computing `U`.
- Property: `reach` at each edge router gives a selected dst route; every selected dst route lies
  in `U i` by the invariant, and `allChecks` checks each is valley-free (`valleyFreeB`,
  up-then-down tiers, turned into `ValleyFree` by `valleyFree_of`) in `requirement`.
- Invariant: computed finite route sets (`KeepsBlock blk (U v)` via `blockRouterCheck` and
  `step_block`), closed by `allChecks` under `native_decide` (`allChecks_ok`), which RULES-b.md
  leaves free.
