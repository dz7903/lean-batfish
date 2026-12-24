# Notes: FatTree.Irregular.K12.valley_free

## Status
**Proved.** `./check.sh trial irregular 12 ValleyFree` reports "Your solution is okay!", and
`audit.sh` reports ok. Nothing remains to prove.

## Files
- `Defs.lean`: `U i` is the closure of the routes for 10.0.0.0/24 that router `i` may hold:
  its base routes, what it redistributes, and what it imports of what its neighbors may hold.
  The closure takes about 7 s in the interpreter. This file also has the per-router checks
  (`routerCheck`, `allChecks`), the BFS depths from edge0_0 (index 108) along "good" links,
  and the parent link `par`.
- `Checks.lean`: `allChecks = true` by `native_decide`.
- `Eventually.lean`: `System.eventually_step`. Under a fair schedule, once the lower-rank
  facts hold forever, a per-router fact that every update re-establishes (given the lower facts
  of the states it reads and a per-router invariant) holds forever.
- `Lemmas.lean`: `localBest_network`, `selectBgp_unique` (one best path per prefix),
  `exports_mem'` (also exports self-originated routes when `exportBgpFromBgpRib`), and
  `originated_cands`.
- `Main.lean`: the proof; `Solution.lean` restates the theorem and uses `Trial.main`.

## Approach
- Invariant `Inv i x`: `KeepsBlock blk (U i) x` (library `step_block`) and `AllFwd x`
  (`step_fwd`). Updates never fail (`update_ok`, `stepCheck`).
- Valley-free: every route in `bgpBest` for the destination is in `U i`, and every route in
  every `U i` passes `vfB` (checked by computation), which implies `ValleyFree`.
- Liveness, by ranks (`Q r i`):
  - rank 0 (`F0`): the next hops the router checks resolve in its main RIB (connected
    routes), and edge0_0's main RIB has its connected route for 10.0.0.0/24;
  - rank d = depth i (`F`): the router selects a route for the destination that it exports
    (active in its main RIB, or originated by itself).
  - edge0_0: the network statement originates a route with receivedFrom = self, which beats
    the connected route by `prefCmp` (`selectBgp_dominant`).
  - other routers: the parent `par i` (one rank lower) exports its selected route. Every
    such route, imported, is accepted with a resolving next hop (`linkGood`, checked).
    Then `bgpCandidates_mem` and `selectBgp_nonempty` apply. The route is active because it
    is the only route for the destination offered to the main RIB (`step_main_block` and
    `selectBgp_unique`).

## Milestones
- 2026-12-19 01:57 start
- 2026-12-19 02:09 U computed, all U valley-free, every router has a depth (by computation)
- 2026-12-19 02:21 proof complete, check.sh passes
