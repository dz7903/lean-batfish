verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-guarded-K40-ValleyFree, 877 lines).

- Eventual stability by `(graph h).eventuallyStable` (Graph.lean:409, in `valley_free_of_ok`,
  applied in Solution.lean:27) on `graph : SystemCBGraph N.system (Quiet N) Idx {}`
  (Graph.lean:361); targets `(v, best)` for every router, connectivity from
  `connected_of_chainsOk` (Graph.lean:412) on one chain per router (from the plan's BFS tree),
  checked by `chainsOk` with k = 0 in `allOk`.
- The CB-graph is the argument: predicates `conn` (main resolves the next hops `P.nh v`),
  `dstMain` (a dst route in main, at the origin) and `best` (a best dst route that is a BGP
  candidate and is active in main or self-originated). Roots: `conn` at every router; `dstMain`
  and `best` (own `[dstMain]`) at edge0_0. Edges `u.best -> v.best` (own `[conn]`) along the
  plan's BFS tree over BGP sessions, each checked by `edgeB`. Obligations `inv_step`,
  `root_conn`, `root_dstMain`, `root_best`, `edge_best`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:60,
  `foldl_cover`) is over a folded list; `bfs` (Plan.lean:52) and `possible` (Possible.lean)
  only compute the untrusted plan that `allOk` re-checks.
- Invariant: `KeepsBlock block (P.u v)`, `AllFwd`, main has routing routes only; valley-freeness
  of every route in `P.u v` (`valleyFreeB`) gives the second half of the requirement.
  `native_decide` checks `allOk network (plan network)` (stepCheck, origin, edges, router checks
  incl. `blockRouterCheck` and `valleyFreeB`, chains), which RULES-b.md leaves free.
