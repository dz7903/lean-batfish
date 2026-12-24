verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-guarded-K40-ValleyFreeDespiteFailures, 1069 lines).

- Eventual stability by `(cbGraph hall).eventuallyStable_chains` with k = 19 and failed links
  `bothWays N F` (Proof.lean:561, in `stable`, applied in Solution.lean:27), on
  `cbGraph : SystemCBGraph N.system (Quiet N) Pred {}` (Proof.lean:526). Failures are handled by
  the CB-graph: every edge router ends 20 link-disjoint chains (`certF`, untrusted, checked by
  `chainsOk` with k = 19 in `chainsAll`).
- The CB-graph is the argument: predicates `conn` (main resolves the neighbours' addresses
  `NH` and holds the router's base dst routes) and `has` (a best BGP dst route that the router
  exports: active in main or self-originated with `exportBgpFromBgpRib`). Roots: `conn` at every
  router; `has` at edge0_0 with own `[conn]`. Edges `src.has -> dst.has` (own `[conn]`) over
  every BGP link passing `linkOk` (32000 edges). Obligations `inv_update`, `root_conn`,
  `root_has`, `edge_has`.
- No induction of its own toward stability: the `induction`s (Lemmas.lean:63,
  `localBest_cover`; Proof.lean:486, `ptw_congr`) are over lists of routes / AS sets; `iterD`
  (Compute.lean:65) only computes the untrusted route sets, re-checked by `blockRouterCheck`.
- Invariant: `KeepsBlock blk (U i)` with computed route sets, plus `AllFwd`; every route of
  `U i` for dst is valley-free (`vfB`, with the tier map `tm` checked against `tierOfAs`).
  `native_decide` checks `allChecks network certF` once (stepCheck, router checks, edge0_0
  checks, tier map, chains), which RULES-b.md leaves free.
