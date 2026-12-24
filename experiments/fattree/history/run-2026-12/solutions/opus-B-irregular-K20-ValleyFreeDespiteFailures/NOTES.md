# NOTES — FatTree.Irregular.K20.valley_free_despite_failures

start: Tue Dec 22 16:47 UTC 2026

## Approach
SystemCBGraph on network.system, block = (· == dst).
- Inv v := KeepsBlock block (U v): routes for dst at v are among a computed finite set U v
  (closure of exports/imports; checked by Network.blockRouterCheck, preserved by step_block).
- Valley-freeness: every route of U v is valley-free (computation).
- Q v .conn: next hops of v's sessions resolve in v's main RIB (root, own=[]).
- Q v .reach: v's bgpBest has an exportable route for dst.
- Edges along links where every U-route of the sender is exported and imported.
- eventuallyStable_chains with 10 link-disjoint chains per edge router (k = 9).

## Progress
- 17:36 Defs.lean: U (fixpoint of uStep after 6 rounds, 40420 routes), allChecks, CB roots/edges
  (3919 edges), chains certificate. Evaluated: allChecks = true, chainsCheckWith 9 = true
  (~2.5 min of evaluation in total, ~1 min of it building the network and U).
- Lemmas.lean: generic lemmas (main RIB keeps distance-0 routes, localBest keeps networks,
  candidates of the origin are not connected routes, origin's candidates include its
  redistributed route).
- 17:41 Graph.lean: the SystemCBGraph (`CB.graph`) for any network passing `allChecks`, its
  verification conditions (root_conn, root_reach at the origin, edge_reach), the requirement
  from the invariant and the targets, and `CB.stable` via `SystemCBGraph.eventuallyStable_chains`.
- 17:42 Solution.lean: two `native_decide` (allChecks, chains certificate with k = 9), then
  `CB.stable`. `lake build` ~40 s; `./check.sh trial irregular 20 ValleyFreeDespiteFailures`
  passes (comparator OK, CB-graph found: eventuallyStable_chains).

## Status
DONE. Nothing remains. No sorry, no axioms beyond the native_decide ones.

## Files
- Defs.lean: computed data (U by fixpoint, checks, roots/edges/targets, chain certificate).
- Lemmas.lean: generic facts about one router's update.
- Graph.lean: the CB-graph and its verification conditions, generic in the network.
- Solution.lean: the theorem.
