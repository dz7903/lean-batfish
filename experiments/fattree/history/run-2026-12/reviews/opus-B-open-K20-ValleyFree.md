verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-open-K20-ValleyFree, 1162 lines).

- Eventual stability is concluded by `(cbGraph hg he hr).eventuallyStable` (Proof.lean:372), on a
  `SystemCBGraph M.system (FatTree.Open M) Idx {}` (Proof.lean:340) with targets `(v, dst)` for
  every router; connectivity by `closure roots edges 8` inside the single `native_decide`
  (Solution.lean:22).
- The CB-graph is the argument: roots `conn` at every router (`g_conn`) and `dst` at edge0_0
  with own `[conn]` (`g_origin`: redistributed connected route -> candidate ->
  `selectBgp_nonempty`); edges `dst -> dst`, own `[conn]`, along a tree (edge0_0 -> aggr0_i ->
  cores -> aggr p_0.. -> edges) checked by `edgeB`, discharged by `g_edge`.
- No induction of its own toward stability: the only `induction` (Steps.lean:124) is over a list
  in `localBest`'s fold. `BlockRej.lean` copies the library's `step_block` with the WAN menu
  replaced by `importRejects` (invariant machinery, not stability theory).
- Invariant: computed finite menus `KeepsBlock blk (U v)`, closedness checked by
  `blockRouterCheck`; RULES-b.md leaves this free. Valley-freeness by `valleyFreeB` (sound by
  `valleyFreeB_sound`) on every route of `U`.
