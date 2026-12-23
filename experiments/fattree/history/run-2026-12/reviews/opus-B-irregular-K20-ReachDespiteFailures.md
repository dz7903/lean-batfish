verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-irregular-K20-ReachDespiteFailures, 755 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` with k = 9 (Generic.lean:44), on a
  generic `SystemCBGraph N.system (FatTree.Quiet N) Idx {}` (Graph.lean:425); ten link-disjoint
  chains per edge router (`findChains`, checked by `chainsOk` inside `allOkB`, `native_decide`,
  Solution.lean:37).
- The CB-graph is the argument: roots `conn` at every router (no own) and `has` at edge0_0
  (own `[conn]`); edges `has -> has`, own `[conn]`, for every session whose export/import of every
  `U`-route for dst is accepted and resolves; VCs proved in Graph.lean from library lemmas.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:101) is over a list in
  `localBest`'s fold.
- Invariant: computed menus `KeepsBlock blk (U v) ∧ AllFwd`, closedness by `blockRouterCheck`
  through `step_block`; RULES-b.md leaves this free.
