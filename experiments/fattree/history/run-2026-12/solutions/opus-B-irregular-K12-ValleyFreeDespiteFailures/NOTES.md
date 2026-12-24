# NOTES — FatTree.Irregular.K12.valley_free_despite_failures

- start: Sat Dec 19 04:51:43 UTC 2026

## Approach
SystemCBGraph on `network.system`, Adm = Quiet, I = `Idx` (conn | orig | has), conclusion by
`SystemCBGraph.eventuallyStable_chains` with k = 5 (6 link-disjoint chains per edge router).
- Inv v s := KeepsBlock blk (U v) s ∧ AllFwd s, where U (Defs.lean) is a computed closure of the
  routes for 10.0.0.0/24 each router can hold (checked with `blockRouterCheck`).
- Q v conn: connected routes in main resolve their addresses (root, every router).
- Q o orig: edge0_0's connected route to dst is in main (root).
- Q v has: some best BGP route for dst with admin ≠ 0 (root at edge0_0 with own [orig];
  edges over every session u→v whose export/import of all of U u passes, own [conn]).
- valley-freeness: every route of U v for dst is checked valley-free by computation.

## Progress
- 05:04 computed: U is a fixpoint, 847 CB-edges, 72 targets, chainsOk true (6 chains each).
- 05:08 generic CB-graph conditions proved (Graph.lean, Lemmas.lean), for any network passing
  `checksB`.
- Sat Dec 19 05:11:21 UTC 2026: Solution.lean done; `./check.sh trial irregular 12 ValleyFreeDespiteFailures` passes
  (comparator accepts, the theorem depends on `SystemCBGraph.eventuallyStable_chains`).

## Files
- Defs.lean: block, closure `U` (fixpoint after 12 rounds), `Idx`, roots/edges/targets, `cert`
  (greedy `findChains`, untrusted; checked by `chainsOk`).
- Lemmas.lean: `exports_mem_adv` (sessions advertise inactive routes, so no need for
  activity in main), `localBest_net`.
- Graph.lean: `Checks`, Inv/Q, root and edge conditions, `graph` (the SystemCBGraph), `main`,
  and `checksB`/`checks_of`.
- Solution.lean: the two `native_decide` facts (checks, chains) and the theorem.

## What remains
Nothing.
