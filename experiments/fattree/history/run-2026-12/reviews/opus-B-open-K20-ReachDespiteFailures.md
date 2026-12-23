verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-open-K20-ReachDespiteFailures, 982 lines).

- Eventual stability is concluded by `graph.eventuallyStable_chains` with 9 failed links
  (Solution.lean:484), on `graph : SystemCBGraph network.system (Open network) Idx {}`
  (Solution.lean:421); targets `(v, has)` for the 200 edge routers, certificates by `findChains`
  checked by `chainsOk` (`ok7`, part of `allOk` by `native_decide`). Failures are handled by
  the link-disjoint chains.
- The CB-graph is the argument: roots `conn` at every router (`conn_update`) and `has` at
  edge0_0 with own `[conn]` (`has_root`); CB-edges `has -> has`, own `[conn]`, over every BGP
  link whose export/import of every route of `U u` for dst is accepted (3990 edges), discharged
  by `has_edge`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:179) is over a list
  in `localBest`'s fold.
- Invariant: computed finite route sets (`KeepsBlock block (U v)`, closure of 42202 routes) kept
  by `step_block`, with WAN input filtered of dst (FROM-WAN rejects INTERNAL first,
  `step_filter`); RULES-b.md leaves this free. FromOrigin by computation over `U`.
