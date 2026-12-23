verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-open-K20-ValleyFreeDespiteFailures, 972 lines).

- Eventual stability is concluded by `(VF.graph hc).eventuallyStable_chains` with k = 9
  (Solution.lean:25), on a `SystemCBGraph network.system (FatTree.Open network) Idx {}`
  (Graph.lean:345); ten link-disjoint chains per edge router (`findChains`, checked by `chainsOk`
  inside the single `native_decide`, Checked.lean:12).
- The CB-graph is the argument: roots `conn` at every router (own `[]`) and `sel` at edge0_0
  (own `[conn]`: redistributed connected route); edges `sel -> sel`, own `[conn]`, over every session
  on which every route of `U u` is exported and imported with the neighbor's address as next hop
  (`sendsAllB`, 4000 edges).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:76) is over a list in
  `localBest`'s fold.
- Invariant: computed menus `KeepsBlock blk (U v) ∧ AllFwd`, closedness by `blockRouterCheck`
  through `step_block`/`step_fwd`; RULES-b.md leaves this free. Open input handled by
  `importRoute_rejectFirst` (FROM-WAN rejects 10/8). Valley-freeness by `valleyFreeB` on every route
  of `U`.
