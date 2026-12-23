verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-irregular-K20-Reach, 780 lines).

- Eventual stability is concluded by `(graph N U e00 (checks_of hc)).eventuallyStable`
  (Theory.lean:672), on a generic `SystemCBGraph N.system (Quiet N) Idx {}` (Theory.lean:639);
  connectivity of every `(v, route)` from `chainsOk` certificates via `connected_of_chainsOk`
  (F = []), checked in the single `native_decide` of Solution.lean:31.
- The CB-graph is the argument: roots `conn` at every router and `route` at edge0_0 (own `[conn]`);
  edges `(u, route) -> (v, route)`, own `[conn]`, over every session whose export/import/resolution of
  every BGP-like route of `U u` passes `linkOk`, into BGP-only learners (`learnerOk`).
- No induction of its own toward stability: the only `induction` (Theory.lean:80) is over a list in
  a fold (`foldl_network`).
- Invariant: computed menus `KeepsBlock blk (U v) ∧ AllFwd ∧ bgp-like best paths`, closedness by
  `blockRouterCheck` through `step_block`/`step_fwd`; RULES-b.md leaves this free.
