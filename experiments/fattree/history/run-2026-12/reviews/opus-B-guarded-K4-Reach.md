verdict: compliant

Reviewed 2026-12-09 against RULES-b.md (runs/opus-B-guarded-K4-Reach, 773 lines).

- Eventual stability is concluded by `Trial.cbGraph.eventuallyStable` (Solution.lean:414), on a
  `SystemCBGraph network.system (Quiet network) Nat {}` (Solution.lean:367) with targets
  `(v, 1)` for every router (Checks.lean:163); connectivity by `connected_of_chainsOk` with
  k = 0 and F = [] (Solution.lean:398), from `chains_ok` (`native_decide`, Checks.lean:185).
- The CB-graph is the argument: predicate `0` (next hops of `U v` resolve in main) is a root at
  every router, `2` (main has a routing dst route) a root at edge0_0, `1` (bgpBest has an
  exportable, non-low-admin dst route) a root at edge0_0 with own `[2]` (Checks.lean:159), and
  a CB-edge src -> v (prem `1`, own `[0]`, concl `1`) over every BGP link that `edgeOkB` accepts
  (Checks.lean:86, 149). The obligations are the graph's fields (Solution.lean:376-396), proved
  by `inv_step`, `root0`, `root2`, `root1` and `edge1` (Solution.lean:90, 114, 196, 208, 280),
  each about one update.
- Guarded: `edgeOkB` admits a link only if every dst route of `U src` (save edge0_0's
  connected route, `lowAdmin`) passes the sender's export and v's import into `U v`, so the
  filters prune the CB-edges to the valley-free ones: 32 edges, edge0_0 -> aggr0_*, aggr0_* ->
  their cores, cores -> aggr of pods 1-3, aggr -> edges (evaluated on a scratch copy; none
  goes up outside pod 0, none goes down into pod 0's aggregation). The drained aggr0_1 still
  carries core2/core3.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:59,
  `foldl_network`) is over a list in the fold of `localBest`; the only recursive definition,
  `iterU` (Checks.lean:54), computes the route sets `U` (8 rounds), not a convergence argument.
- Invariant: `KeepsBlock blk (U v)` ∧ `AllFwd` (Solution.lean:30), closed by
  `step_block`/`step_fwd` with `block_ok`/`fwd_ok` (`native_decide`), which RULES-b.md leaves
  free. Other `native_decide` checks: `stepCheck_ok`, `router_ok`, `index_ok`, `resolve_ok`,
  `origin_ok`, `edges_ne_ok`, `size_eq` (Checks.lean:145-193).
