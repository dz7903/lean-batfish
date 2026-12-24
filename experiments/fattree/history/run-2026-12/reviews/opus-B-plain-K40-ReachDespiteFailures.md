verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-plain-K40-ReachDespiteFailures, 1538 lines).

- Eventual stability by `(graph hc).eventuallyStable_chains` (CBG.lean:115, in
  `stable_of_chains`, applied in Solution.lean:51) on
  `graph : SystemCBGraph N.system (Quiet N) Idx {}` (CBG.lean:59), targets `(v, sel)` for every
  edge router; the 19 failed links are handled by the CB-graph: 20 link-disjoint chains per
  target (`ChainIndex.chains`, Chains.lean, untrusted) checked by `chainsOk` with k = 19 under
  `native_decide` (`certOk`), and the failed links matched to `F` via `sameLink`.
- The CB-graph is the argument: predicates `conn` (next hops of all sessions resolve in main;
  edge0_0 holds its connected dst route) and `sel` (a selected, advertised dst route exists;
  every best dst route has AS-path length <= dR v) (`QN`, Graph.lean:21). Roots (`rootsL`,
  CBG.lean:17): `conn` at every router, `sel` at edge0_0 with own `[conn]`. Edges (`edgesL`,
  CBG.lean:22): `sel u -> sel v` with own `[conn]` over every session with dR v = dR u + 1.
  Obligations `conn_step`, `sel_origin_step`, `sel_edge_step` (Graph.lean), the last with
  `beats` for dominance of the shorter path.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:43) is over a
  folded list in `localBest`; `GoodL` (Path.lean:35) is a structural predicate on AS paths, and
  `dR` is read off the AS number, not computed by an induction over time or distance.
- Invariant `InvN` (Cands.lean:25): `AllFwd`; best routes are BGP, not generated, and dst
  routes satisfy `DstOk` (`GoodL` AS path walking down the distances to the origin, length >=
  dR v, no communities, MED 0); non-BGP main routes are base routes. Proved by hand
  (`step_inv`, `cands_ok`, Export.lean). `native_decide` checks `netCheck` (stepCheck, origin
  and per-router/per-session network facts, Check.lean) and `certOk` (the chains).
