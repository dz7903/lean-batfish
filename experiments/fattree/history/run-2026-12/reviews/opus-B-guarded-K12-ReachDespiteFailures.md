verdict: compliant

Reviewed 2026-12-19 against RULES-b.md (runs/opus-B-guarded-K12-ReachDespiteFailures, 735 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` (Solution.lean), on a
  `SystemCBGraph network.system (Quiet network) Idx {}` with `k = 5`, failed links
  `bothWays network F`, and targets `(v, sel)` for every edge router. The failures are handled
  by the CB-graph: 6 link-disjoint chains per target from `findChains`, `chainsOk … 5` checked
  by `native_decide` (`chains_ok`). The requirement follows directly from `Q v .sel`.
- The CB-graph is the argument: `conn` (session next hops resolve, own connected routes in the
  main RIB) is a root at every router; `sel` (a best BGP path for the destination with
  distance >= 1 or non-routing) is a root at `edge0_0` given its own `conn` (`root_sel`), and a
  CB-edge `sel u` + `conn v` -> `sel v` on each BGP link `u -> v` whose routes pass (`edgeOkB`,
  computed, 864 edges), with `conn_of`, `root_sel`, `edge_sel` as the CB-graph's obligations.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:95) is over a
  list in the `localBest` fold of a single update.
- Invariant: computed finite route sets (`KeepsBlock blk (UU v)` closed by
  `blockRouterCheck`/`native_decide`) plus `AllFwd`, which RULES-b.md leaves free.
