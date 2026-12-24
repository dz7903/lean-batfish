verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-guarded-K40-ReachDespiteFailures, 864 lines).

- Eventual stability by `(graph ...).eventuallyStable_chains` with k = 19 and failed links
  `bothWays N F` (Generic.lean:675, in `reach_of_checks`, via `reach_of_allChecks`
  Generic.lean:744, applied in Solution.lean:36), on `graph : SystemCBGraph N.system (Quiet N)
  Idx {}` (Generic.lean:629). Failures are handled by the CB-graph: every edge router ends 20
  link-disjoint chains (`chainsFor`, untrusted, checked by `chainsOk` with k = 19).
- The CB-graph is the argument: `Idx = Bool`, predicates `conn` (main RIB is a `mainRib`, session
  remote IPs resolve, the router's connected dst route is in main) and `sel` (a best dst path that
  the router exports: active in main or self-originated). Roots: `conn` at every router; `sel` at
  edge0_0 with own `[conn]`. Edges `src.sel -> v.sel` (own `[conn]`) over every BGP link passing
  `edgeChk` (32000 edges). Obligations `step_inv`, `conn_of_step`, `orig_step`, `edge_step`.
- No induction of its own toward stability: the only `induction` (Generic.lean:214,
  `localBest_net`) is over the `localBest` fold; `iterD` (Universe.lean) only computes the
  untrusted route sets, re-checked by `blockRouterCheck`.
- Invariant: `KeepsBlock blk (U v)` with computed route sets, plus `AllFwd`. `native_decide`
  checks `allChecksB` once (stepCheck, `routerChk` on every router, `origChk`, the chains,
  `noSelfB`), which RULES-b.md leaves free.
