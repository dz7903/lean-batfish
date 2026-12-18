verdict: compliant

Reviewed 2026-12-09 against RULES-b.md (runs/opus-B-plain-K4-ReachDespiteFailures, 1060 lines).

- Eventual stability under the failed link is concluded by
  `CB.graph.eventuallyStable_chains` (Solution.lean) with k = 1, on a
  `SystemCBGraph network.system (Quiet network) Idx {}` (Idx = conn | route); targets are
  `(v, route)` for every edge router, each with two link-disjoint chains (`findChains`,
  checked by `chainsOk` with `native_decide`). The failures are handled by the CB-graph's
  chains, not by a separate argument (`failed_links` only relates `bothWays F` to `F`).
- The CB-graph is the argument: roots `conn` at every router (next hops resolve; edge0_0's
  connected route in main) and `route` at edge0_0 (origination); CB-edges u -> v over every
  BGP link with dist v = dist u + 1, premise `route` at u, own `conn` at v. The obligations are
  the graph's fields (`inv_update'`, `conn_update`, `origin_update`, `edge_update` in
  Steps.lean).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:51,
  `cover_foldl`) is over a list in the fold of `localBest`.
- Invariant: computed finite route sets (`KeepsBlock blk (U v)`, ~36k routes, closed by
  `step_block`/`blockRouterCheck` with `native_decide`), which RULES-b.md leaves free.
