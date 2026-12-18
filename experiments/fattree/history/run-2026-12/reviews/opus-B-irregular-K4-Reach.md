verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-irregular-K4-Reach, 875 lines).

- Eventual stability is concluded by `Proof.graph.eventuallyStable` (Solution.lean:20) on
  `graph : SystemCBGraph network.system (Quiet network) Nat {}` (Graph.lean:430), with targets
  `(v, 1)` for every router; connectivity of the targets by `native_decide`
  (`all_connected`, Graph.lean:68). The requirement is read off `Has` (Solution.lean:23-27).
- The CB-graph is the argument: predicate `0` (`Conn`: main RIB resolves the BGP neighbors'
  addresses and holds the router's connected route for the destination) is a root at every
  router (`conn_update`, Graph.lean:178); predicate `1` (`Has`: a best path for the destination
  that the router sends, i.e. its own or active in main) is a root at edge0_0 with own `[0]`
  (`origin_update`, Graph.lean:300) and a CB-edge u -> v, own `[0]`, for every link that passes
  `edgeOk`/`linkOk` (Graph.lean:58-65, Checks.lean:77: every destination route the sender may
  hold is exported, imported, with a resolvable next hop), so a link whose policy could deny a
  route gets no edge; `edge_update` (Graph.lean:339) is the per-link obligation.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:73,
  `localBest_network`) is over a list in the fold of `localBest`; the recursive `iter`
  (Universe.lean:58) iterates the closure that computes the route universes `UA`/`UB`, 8 rounds,
  not a statement about time, routers or distances.
- Invariant: computed finite route sets (`KeepsBlock` with `UA`/`UB`, two blocks: destination and
  /31 link prefixes), kept by `step_block` with `blockRouterCheck` checked by `native_decide`
  inside `routerOk` (Checks.lean:27, Graph.lean:80); RULES-b.md leaves this free.
- `native_decide` (Checks.lean:90-100, Graph.lean:69-86) checks indices, `routerOk`,
  `learnerOk`, `originOk`, `stepCheck` and the CB-graph's connectivity; group B, so checks over
  computed route lists are allowed.
