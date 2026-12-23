verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-guarded-K20-ValleyFreeDespiteFailures, 823 lines).

- Eventual stability is concluded by `(graph N U o hall).eventuallyStable_chains` (Main.lean:426)
  with k = 9 and failed links `bothWays F`; targets are the route predicate of the 200 edge
  routers, each with 10 link-disjoint chains (`findChains`, checked by `chainsOk` with
  native_decide).
- The CB-graph is the argument: `false` (conn: next hops of `U v` resolve; edge0_0 holds a
  routing route for dst) is a root at every router; `true` (route: a best BGP path for dst that
  the router exports) is a root at edge0_0 owning `false`, with CB-edges `true -> true` over each
  BGP link u -> v whose exports of `U u` are imported into `U v`, owning v's `false`. The VCs in
  Main.lean (conn roots, origin root, edge) are the CB-graph's obligations.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:58) is a list
  induction.
- Invariant: computed finite route lists (`KeepsBlock` with `U = Utab network 6`, closed by
  `blockRouterCheck` in `allB`, native_decide) and `AllFwd`, which RULES-b.md leaves free; the
  valley-free half follows from every route of `U v` being checked valley-free.
