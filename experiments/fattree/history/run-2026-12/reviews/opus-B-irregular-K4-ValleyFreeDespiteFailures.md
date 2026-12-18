verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-irregular-K4-ValleyFreeDespiteFailures, 855 lines).

- Eventual stability is concluded by `graph.eventuallyStable_chains` (Solution.lean:102) on
  `graph : SystemCBGraph network.system (Quiet network) Idx {}` (Solution.lean:34), k = 1,
  failed links `bothWays network F`; targets `(v, sel)` for every edge router; two link-disjoint
  chains per target found by the library's `findChains` (untrusted) and checked by `chainsOk`
  under `native_decide` (`f_chains`, Solution.lean:82). Distinct endpoints of the failed links
  from "no self sessions" (native_decide).
- The CB-graph is the argument: predicates `conn` (main resolves every neighbour address of
  `nhIps v`), `connD` (edge0_0's main has a routing dst route) and `sel` (a non-connected dst
  route in bgpBest, active in main or self-originated), Roots.lean:9. Roots: `conn` at every
  router, `connD` and `sel` (own `[connD]`) at edge0_0 (Universe.lean:116). Edges: `sel` u ->
  `sel` v with own `[conn]` for every BGP link into a non-origin router passing `edgeOk`/`linkOk`
  (every `UD u` dst route is exported, imported for dst with a resolvable next hop;
  Universe.lean:101-126). `root_conn`, `root_connD`, `root_sel` (Origin.lean:175, own lemmas on
  `localBest` keeping the network statement) and `edge_sel` (Edges.lean:106) discharge them.
- No induction of its own toward stability: the only induction is `Array.foldl_induction` in
  `localBest_network` (Origin.lean:53), over the fold of `localBest`; `closureArr` is a bounded
  8-round closure computing the invariant's route sets. No time/router/distance induction.
- Property: reachability from the `sel` targets; valley-freeness from the invariant: every
  selected dst route is in `UD i`, and `f_vf` (native_decide, Solution.lean:74) checks every dst
  route of every `UD i` has an up-then-down tier path.
- Invariant: computed finite route sets (`KeepsBlock blockD UD ∧ KeepsBlock blockC UC`, closed by
  `blockRouterCheck` under `native_decide`, kept by `step_block`), which RULES-b.md leaves free.
  `native_decide` also checks `stepCheck`, indices, connected /31s, origin facts, no add-path,
  export-from-BGP-RIB, targets and chains.
