verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-guarded-K20-ReachDespiteFailures, 782 lines).

- Eventual stability is concluded by `(graph hc).eventuallyStable_chains` (Graph.lean:467, in
  `reach_of_checks`), on a `SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:405); the
  conclusion is `EventuallyStableExcept (bothWays N F)` and Solution.lean:24 applies it via
  `reach_of_allChecks` with `allChecks ... 9` by `native_decide`.
- Failures are handled by the CB-graph: `k + 1 = 10` link-disjoint chains to every edge
  router's `dst` (found by the library's `findChains`, checked by `chainsOk` inside
  `allChecks`); the only extra obligation is that the failed links of `bothWays F` are real,
  non-self links (`noSelfB`), discharged at Graph.lean:476-490.
- CB-graph: predicates `conn` (main RIB is a `mainRib` holding the connected routes) and `dst`
  (a best path for dst kept for export); roots `conn` at every router and `dst` at the origin
  (own `conn`); edges `dst(src) -> dst(dst)` over BGP sessions (own `conn`), filtered by
  `edgeB`; obligations `root_update`/`edge_update`/`inv_update` proved generically from the
  Boolean checks (`Checks.origin_update`, `conn_update`, `edge_update`, `inv_update`).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:116,
  `localBest_network`) is over a list in a fold of the local-best selection; no recursive
  defs in proofs (Data.lean's fixpoint is untrusted data).
- Invariant: `KeepsBlock blk (U v)` with computed route sets `U` (untrusted fixpoint in
  Data.lean), closed by `blockRouterCheck`/`native_decide`, which RULES-b.md leaves free.
