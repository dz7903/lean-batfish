verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-plain-K40-Reach, 1349 lines).

- Eventual stability by `(cbGraph ho hall).eventuallyStable` (Graph.lean:83, in
  `reach_of_checks`, applied in Solution.lean:30) on
  `cbGraph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:36), targets `(v, sel)` for
  every router; connectivity from one chain per target (`findChains`, checked by `chainsOk`
  with k = 0 under `native_decide`, read back by the library's `connected_of_chainsOk`).
- The CB-graph is the argument: predicates `conn` (next hops of all sessions resolve in main;
  the origin holds its connected dst route) and `sel` (a best dst route exists, every one with
  AS-path size <= dist v). Roots: `conn` at every router, `sel` at edge0_0 with own `[conn]`.
  Edges: `sel parent(v) -> sel v` with own `[conn]` along the BFS tree (Defs.lean:165).
  Obligations `conn_step`, `sel_origin`, `sel_edge` (Conditions.lean), the last using
  `prefCmp_shorter` for dominance of the shorter path.
- No induction of its own toward stability: the only `induction` (Core.lean:260,
  `localBest_network`) is over a folded list; `bfs` (Compute.lean) only computes untrusted
  parameters that `allChecks` re-checks; `ValidPath` is a predicate, not an induction over time
  or distance.
- Invariant: `AllFwd`; main-RIB dst routes are base routes or best BGP routes; best dst routes
  are `Good` (BGP, not generated, empty communities, `ValidPath` AS path of length >= dist v),
  proved by hand (`inv_step`, `cand_good`, Export.lean closed forms of the export policy).
  `native_decide` checks `params_o`, `allChecks` (network facts) and `chainsCheck`.
