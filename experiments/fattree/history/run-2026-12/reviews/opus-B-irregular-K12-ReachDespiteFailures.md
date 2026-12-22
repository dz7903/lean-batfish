verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-irregular-K12-ReachDespiteFailures, 832 lines).

- Eventual stability is concluded by `(graph hc e0F he0).eventuallyStable_chains`
  (Graph.lean:569, in `reach_of_chains`), on `graph : SystemCBGraph N.system (Quiet N) Idx {}`
  (Graph.lean:521), with k = 5, F = `bothWays N F` and F₀ = F (`hk : F.length ≤ 5`); the side
  condition that every failed directed link is a non-self link up to direction of F₀ is proved at
  Graph.lean:582-592. Targets are `(i, dst)` for every edge router (`targetsOfN`, Graph.lean:553);
  `dst` gives `Selects` directly (Graph.lean:575-581). Solution.lean only supplies the checks and
  calls `reach_of_chains`.
- Failures are handled by the CB-graph: `certs` = `findChains 6` (untrusted search, Defs.lean:72)
  checked by the library's `chainsOk ... 5` under `native_decide` (Solution.lean:30-33), i.e. six
  pairwise link-disjoint chains per edge router (72 edge routers).
- The CB-graph is the argument: predicates `conn` (connected subnets present and resolvable in
  main) and `dst` (a selected dst route in `U v`, active in main, or edge0_0's redistributed
  one). Roots: `conn` at every router with no own predicates, `dst` at edge0_0 with own `[conn]`
  (`rootsOfN`, Graph.lean:82). Edges: `dst` u -> `dst` v with own `[conn]` for every session
  u -> v passing `edgeCheckN` (Graph.lean:64-80): every `U u` route exported over the session is
  imported with a resolvable next hop (847 edges). Obligations `root_update` / `edge_update`
  (Graph.lean:535-549) are discharged by per-router update lemmas (`conn_root`, `e0_root`,
  `edge_update` with `active_of`).
- No induction of its own toward stability: the only `induction` (Helpers.lean:19,
  `foldl_network`) is over the list of a fold; the only recursive definition (`fixU`,
  Defs.lean:50) is a bounded 20-round computation of the invariant's route sets `UT`; no
  well-founded recursion, no time/router/distance induction.
- Invariant: `AllFwd`, no non-routing route in main, and computed finite route sets (`KeepsBlock`
  with `U`, closed by `blockRouterCheck` inside `routerCheck`), which RULES-b.md leaves free.
  `native_decide` (Solution.lean:21,24,26,33; Defs.lean:62) checks `stepCheck`, the per-router
  checks (incl. closure), `e0Check`, the edge0_0 index and the chain certificates (which evaluates
  `edgeCheckN` while building `edges`; `mem_edgesOfN` reads it back for `edge_update`).
