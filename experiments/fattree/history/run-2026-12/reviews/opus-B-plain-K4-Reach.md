verdict: compliant

Reviewed 2026-12-09 against RULES-b.md (runs/opus-B-plain-K4-Reach, 987 lines).

- Eventual stability is concluded by `cbGraph.eventuallyStable` (Solution.lean), on a
  `SystemCBGraph network.system (Quiet network) Bool {}` with targets `(v, true)` for every
  router; connectivity of the targets by `native_decide` (`connected_all`).
- The CB-graph is the argument: predicate `false` (next hops resolve; edge0_0 holds its connected
  route) is a root at every router; predicate `true` (only shortest routes in bgpBest/main, one of
  them advertised) is a root at edge0_0 and a CB-edge parent(v) -> v for every other router, with
  the per-router update lemmas (`base_update`, `origin_update`, `edge_update`) as the CB-graph's
  obligations.
- No induction of its own toward stability: the only `induction` (Proof.lean:100, `foldl_net`)
  is over a list in a fold of the RIB computation.
- Invariant: computed finite route sets (`KeepsBlock` with `U`, closed by
  `blockRouterCheck`/`native_decide`), which RULES-b.md leaves free.
