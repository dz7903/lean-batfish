verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-guarded-K20-Reach, 913 lines).

- Eventual stability is concluded by `(graph hall).eventuallyStable` (Proof.lean:502, `reach_of`),
  on a `SystemCBGraph N.system (FatTree.Quiet N) Idx {}` (Proof.lean:470) with targets `(v, .sel)`
  for every router; connectivity from `connected_of_chainsOk` (Proof.lean:506) on chains found by
  search and checked by `chainsOk` with k = 0 inside `allB`. Solution.lean:23 applies `reach_of`
  to `allB network (Uarr network) = true` (`native_decide`, Solution.lean:19).
- The CB-graph is the argument: predicates `conn` (BGP session remote IPs resolve in main RIB),
  `base` (a routing dst route in main), `sel` (a dst route in bgpBest that is active in main, or
  self-originated at the origin). Roots: `conn` at every router; `base` and `sel` (own `base`) at
  edge0_0. CB-edges `src.sel -> v.sel` (own `conn`) for every BGP session passing `linkB`, v not
  the origin. Obligations `conn_step`, `base_step`, `sel_origin_step`, `sel_edge_step`, `step_inv`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:80,
  `localBest_network`) is over a list in the `localBest` fold; `iterU` (Data.lean) is structural
  recursion computing the route sets, not a stability argument.
- Invariant: `KeepsBlock block (UofA UA v)` with computed route sets `Uarr` (fixpoint of
  origination/export/import, 12 rounds) closed by `blockRouterCheck`, plus `AllFwd`, all checked
  by `native_decide`, which RULES-b.md leaves free.
