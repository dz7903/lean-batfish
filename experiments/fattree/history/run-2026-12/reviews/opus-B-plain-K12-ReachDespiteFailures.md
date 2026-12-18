verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-plain-K12-ReachDespiteFailures, 1420 lines).

- Eventual stability is concluded by `graph.eventuallyStable_chains` (Solution.lean) on
  `graph : SystemCBGraph network.system (Quiet network) Pred {}` (Graph.lean), targets
  `(v, route)` for every edge router, k = 5.
- The CB-graph is the argument: roots `conn` at every router (`conn_root`), `dstMain` and
  `route` (own [dstMain]) at edge0_0 (`dstMain_root`, `route_root`); CB-edges `route -> route`
  over every BGP session from u to v with D v = D u + 1, own [conn] (`route_edge`, by
  dominance of shorter AS paths).
- Failures handled by the CB-graph: 6 link-disjoint chains per target found by `findChains`
  (untrusted) and checked by `chainsOk ... 5` with `native_decide` (`cert_ok`); the failed
  links of `bothWays F` are matched to `sameLink` in the theorem. No separate failure argument.
- No induction of its own toward stability: the only `induction` (Cands.lean:81) is over a
  list in a fold that keeps a route per network. Hop distances `D` are a fixed 8-round
  relaxation (data, not an argument).
- Invariant `InvN` written by hand on attributes (AllFwd; dst routes in bgpBest are BGP,
  not generated, no NO_ADVERTISE/NO_EXPORT, |AS path| >= D v with a distance-consistent AS
  sequence; non-BGP dst routes in main are base routes). `native_decide` checks network facts
  (`netCheck`), oIdx bound and the chain certificate, which RULES-b.md leaves free.
