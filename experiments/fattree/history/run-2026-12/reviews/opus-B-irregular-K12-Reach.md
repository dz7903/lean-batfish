verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-irregular-K12-Reach, 819 lines).

- Eventual stability is concluded by `(graph hok ⟨e00, he⟩ ho).eventuallyStable`
  (Proof.lean:459, `reachOfOk`) on `graph : SystemCBGraph network.system (Quiet network) Idx {}`
  (Proof.lean:428), with targets `(v, .dst)` for every router; connectivity of the targets from
  the library's `closure` (8 rounds) and `connected_of_mem_closure`, checked in `connOk`
  (Checks.lean:186) by `native_decide`. The requirement is read off `Q v .dst`
  (Proof.lean:470-472).
- The CB-graph is the argument: predicate `conn` (main RIB resolves the session next hops `nhs v`
  and holds the router's own routes for the destination) is a root at every router
  (`root_conn`, Proof.lean:171); predicate `dst` (a BGP best path for the destination that the
  router exports: active in main, or locally originated with `exportBgpFromBgpRib`) is a root at
  edge0_0 with own `[conn]` (`root_dst`, Proof.lean:288) and a CB-edge u -> v, own `[conn]`, for
  every BGP link that passes `edgeOk` (Checks.lean:97: every destination BGP route of `UD u` is
  exported, imported, with a next hop in `nhs v`), so a link whose policy could deny a route gets
  no edge; `edge_dst` (Proof.lean:354) is the per-link obligation.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:61,
  `localBest_network`) is over a list in the fold of `localBest`; the recursive `iterU`
  (Checks.lean:59) iterates the closure that computes the route universe `UD`, 8 rounds, not a
  statement about time, routers or distances.
- Invariant: computed finite route sets (`KeepsBlock blockD (UD v)` and `AllFwd`, one block: the
  destination prefix), kept by `step_block`/`step_fwd` with `blockRouterCheck` checked by
  `native_decide` inside `routerOk` (Checks.lean:126); RULES-b.md leaves this free.
- `native_decide` (Solution.lean:17, `allOk`) checks `stepCheck`, `routerOk`, `relayOk`,
  `originOk`, `edgesOk` and the CB-graph's connectivity; group B, so checks over computed route
  lists are allowed.
