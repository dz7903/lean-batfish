# NOTES — FatTree.Plain.K4.reach_despite_failures

- date: Wed Dec  9 16:54 UTC 2026 — start.
- date: Wed Dec  9 17:05 UTC 2026 — computed data and Boolean checks pass (native_decide).
- date: Wed Dec  9 17:16 UTC 2026 — **done**: `Solution.lean` proves the theorem, no `sorry`;
  `./check.sh trial plain 4 ReachDespiteFailures` reports "Your solution is okay!".

## Status
Proved, and checked with `check.sh`. Nothing remains.

## Approach
Block = the destination prefix 10.0.0.0/24 (`blk`).

1. **Safety, computed (`Data.lean`, `Block0-3.lean`).** `Uall` is the closure of the routes for the
   destination a router can hold: base routes, then export/import over every session and
   redistribution, iterated to a fixpoint (≈ 40k routes in total, AS-loop prevention keeps it finite).
   `Network.blockRouterCheck` (library) is checked for every router with native_decide, so the
   library's `step_block` gives the invariant `KeepsBlock blk (UU i)` at all times (`keeps_run`).
2. **Distances and shortest routes.** `dist` = BFS distance from `edge0_0` (router 12) over all
   sessions (failed or not). `SS v` = routes of `UU v` for the destination with AS-path length
   `dist v`. Computed checks (`Checks.lean`, `Facts.lean`):
   - every route of `SS v` beats every other route of `UU v` for the destination
     (`prefCmp`, both ways, so `selectBgp_dominant` applies);
   - each route of `SS v` is either the router's own (sent because `exportBgpFromBgpRib`)
     or minimal in the main RIB (so active, so exported);
   - for each link u→v with `dist u + 1 = dist v` (`linkGood`): the exports of `SC u`
     import into `SS v`; each route of `SS u` is exported/imported with a next hop in a
     connected subnet of `v`; routes from other neighbors have a different `receivedFrom`
     (so `evictSameSource` keeps a shortest one); all routes of `UU v` are BGP routes;
   - root (`rootB`): `edge0_0` redistributes its connected route and imports nothing.
   - `chainB a b`: for every pair `(a, b)` (the failed link, both directions) every edge router
     is reached from the root along links with `dist +1` avoiding `{a,b}`.
3. **One update (`StepG.lean`).** `G v x`: v's best paths for the destination are all in `SS v`,
   one exists and is sent, and its main-RIB routes for the destination are in `SC v`.
   `G_root`: after the root updates having already built its main RIB (`W`), `G root` holds.
   `G_child`: if `v` reads `G` of its parent `u` and itself has its connected routes (`W`),
   then `G v` holds after the update.
4. **Runs (`Run.lean`).** Liveness + freshness of the non-failed links (and self links, since
   no router has a session with itself) give eventual `G` along the chain (`good_chain`);
   `Solution.lean` combines over the finitely many edge routers.

## Files
Data (closure, distances), Checks (Boolean checks), Facts/Block0-3 (native_decide),
Lemmas (generic: `exports_mem'`, `mem_mainRib_of_min`, `localBest_has`, `step_main'`),
Unpack (checks as props), Step/StepG (one update), Run (runs), Solution.
