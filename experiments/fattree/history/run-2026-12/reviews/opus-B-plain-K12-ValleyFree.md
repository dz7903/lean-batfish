verdict: compliant

Reviewed 2026-12-18 against RULES-b.md (runs/opus-B-plain-K12-ValleyFree, 1325 lines).

- Eventual stability is concluded by `Trial.G.eventuallyStable` (Solution.lean), on
  `G : SystemCBGraph network.system (Quiet network) Idx {}` with targets `(v, best)` for every
  router; connectivity by `closure roots edges 6` checked with `native_decide` (`closure_ok`).
- The CB-graph is the argument: `conn` (BGP neighbours resolvable, own dst base routes in main)
  is a root at every router (`conn_update`); `best` (a selected dst route of length dist v with
  empty communities, every selected one of length dist v) is a root at edge0_0 own [conn]
  (`root_update`) and a CB-edge over each BGP link from u with dist v = dist u + 1, own [conn]
  (`edge_update`).
- No induction of its own toward stability: the only `induction` (Helpers.lean:113) is over a
  list in the `localBest` fold.
- Invariant written by hand on attributes (`Inv`/`goodB`: AS-path length >= dist v, and a path
  of exactly dist v has `pathTiers = T v` and goes through closer ASes); the requirement follows
  from `best` + `Inv`, with `T v` of an edge router one of three up-then-down tier lists.
  `native_decide` checks configuration facts (allOkB per router/link, stepCheck, N.size, dist,
  edge tier lists, closure), which RULES-b.md leaves free.
