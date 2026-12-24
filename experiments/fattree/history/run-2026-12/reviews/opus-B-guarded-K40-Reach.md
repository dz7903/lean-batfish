verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-guarded-K40-Reach, 1050 lines).

- Eventual stability by `(cbGraph hF).eventuallyStable_chains` (Proof.lean:525, in
  `reach_of_checks`, applied in Solution.lean:30) with k = 0 and `fairExcept []`, on
  `cbGraph : SystemCBGraph N.system (Quiet N) Idx {}` (Proof.lean:497); targets `(v, dst)` for
  every router, one chain each (`chainOf`, the path of parents to the origin), checked by the
  library's `chainsOk` inside `graphChecks` (Defs.lean:239).
- The CB-graph is the argument: predicates `base` (the router's connected admin-0/metric-0 base
  routes are in main) and `dst` (a best dst route with BGP attributes). Roots: `base` at every
  router; `dst` at edge0_0 with own `[base]`. Edges `parent(v).dst -> v.dst` with own `[base]`
  along the fat-tree tree edge0_0 -> aggr0_i -> core -> aggr -> edge (Defs.lean:190-205), each
  checked by `edgeOkB`. Obligations `inv_update`, `base_update`, `orig_update`, `dst_update`
  (Proof.lean), the last using `exports_mem_adv` (advertise-inactive sessions) and the
  dominance check `domOkB` for the selection.
- No induction of its own toward stability: the only `induction` (Proof.lean:73,
  `localBest_cover`) is over the folded list in `localBest`; `iterD` (Defs.lean:97) only computes
  the untrusted table `T`, which `blockRouterCheck` re-checks.
- Invariant: `KeepsBlock blk (T[v])` and the main RIB is a `mainRib`. `native_decide` checks the
  router checks `routerOkAll` (stepCheck, index, `blockRouterCheck` on the computed table,
  `domOkB`, `redistBgpB`) split over 16 chunk modules, and `graphChecks` (origin, edges, chains)
  in Graph.lean; RULES-b.md leaves this free.
