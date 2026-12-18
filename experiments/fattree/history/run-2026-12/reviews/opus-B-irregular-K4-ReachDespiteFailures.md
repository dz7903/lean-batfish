verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-irregular-K4-ReachDespiteFailures, 775 lines).

- Eventual stability is concluded by `graph.eventuallyStable_chains` (Solution.lean:157), on
  `graph : SystemCBGraph N.system (Quiet N) Pred {}` (Solution.lean:109), with k = 1,
  F = `bothWays network F` and F₀ = F (`hk : F.length ≤ 1`); the side condition that every failed
  directed link is a non-self link up to direction of F₀ is proved at Solution.lean:162-172.
  Targets are `(i, has)` for every edge router (Graph.lean:103); `has` gives `Selects` directly
  (Solution.lean:159-161).
- Failures are handled by the CB-graph: `cert` = `findChains` (untrusted search, Graph.lean:106)
  checked by the library's `chainsOk ... 1` under `native_decide` (Solution.lean:58), i.e. two
  pairwise link-disjoint chains per edge router.
- The CB-graph is the argument: predicates `ready` (session next hops resolve), `conn` (edge0_0's
  connected dst route in main), `has` (a dst best path from the menu, kept for export). Roots:
  `ready` at every router, `conn` at edge0_0, `has` at edge0_0 with own `[conn]`
  (Graph.lean:87-91). Edges: `has` u -> `has` v with own `[ready]` for every session u -> v
  passing `edgeOkB` (Graph.lean:93-97, Generic.lean:302): every `good u` route exported over the
  session is imported for dst with a resolvable next hop. Obligations `root_update` /
  `edge_update` (Solution.lean:123-145) are discharged by per-router update lemmas
  (`ready_root`, `conn_root`, `has_of_cand` with `cand_of_origin` / `cand_of_edge`).
- No induction of its own toward stability: the only `induction` (Generic.lean:99,
  `localBest_network`) is over the list folded by `localBest`; the only recursive definition
  (`menus`, Graph.lean:59) is a bounded 8-round computation of the invariant's menus; no
  well-founded recursion, no time/router/distance induction.
- Invariant: computed finite route sets (`KeepsBlock` with menus `U`, closed by
  `blockRouterCheck` inside `routerChecks`, plus `AllFwd`), which RULES-b.md leaves free.
  `native_decide` (Solution.lean:34,38,46,50,59; Graph.lean:75) checks `stepCheck`, the per-router
  checks (incl. menu closure), `connOkB`/`originOkB` at edge0_0, no self-sessions, the size and
  the chain certificates (which evaluates `edgeOkB` while building `edges`; `mem_edges`,
  Solution.lean:72, reads it back as a hypothesis of `edge_update`).
