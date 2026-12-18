verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-guarded-K4-ValleyFree, 721 lines).

- Eventual stability is concluded by `G.eventuallyStable` (Solution.lean, `valley_free`) on a
  `SystemCBGraph network.system (Quiet network) Ix {}` with targets `(v, sel)` for every router;
  connectivity by `connected_sel` (`native_decide` on `connected rootList edgeList`).
- The CB-graph is the argument: `conn` (session next hops resolve; own connected dst route in
  main) is a root at every router; `sel` (bgpBest has a dst route that is active or
  self-originated, admin >= 20 if routing) is a root at edge0_0 (`origChk`, own `[conn]`) and a
  CB-edge u -> v (prem `sel`, own `[conn]`) wherever `edgeChk u v` holds (some session over
  which every selectable dst route of `U u` is exported and imported with next hop u's
  address). NOTES lists the resulting tree: edge0_0 -> aggr0_*, aggr0_* -> cores and edge0_1,
  cores -> aggregation of pods 1-3, those -> their edge routers. Obligations `root_conn`,
  `root_sel`, `edge_sel` (Graph.lean:145/182/229), each about one update.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:107) is over a
  list in the `localBest` fold; `iterU` computes `U` (6 rounds).
- Invariant: `KeepsBlock blk (U v) ∧ AllFwd`, closed by `step_block` with `blockRouterCheck`
  (`routerChk_all`, `native_decide`), which RULES-b.md leaves free. Valley-freeness: every dst
  route of `U v` passes `vfB` (tiers up-then-down, checked in `routerChk`), so the selected
  route, being in `U v` by the invariant, is valley-free (`valleyFree_of_vfB`).
