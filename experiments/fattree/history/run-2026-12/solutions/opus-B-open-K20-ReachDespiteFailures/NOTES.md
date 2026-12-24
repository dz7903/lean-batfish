# NOTES — FatTree.Open.K20.reach_despite_failures

## Approach
SystemCBGraph on `network.system`, conclusion from `SystemCBGraph.eventuallyStable_chains` (k = 9).
- Block = {10.0.0.0/24}. `U v`: finite set of routes router v may ever hold for dst, computed as a
  closure (export/import/redistribute). Inv v := KeepsBlock block (U v).
- Inv preserved via library `step_block` with empty menus; the WAN input is first filtered of
  in-block routes (the cores' FROM-WAN rejects INTERNAL = 10.0.0.0/8 first), so the step is unchanged.
- Q v conn: connected routes in main (next hops of BGP neighbors resolve; edge0_0 has its
  connected 10.0.0.0/24). CB-root for every router.
- Q v has: some route for dst in bgpBest. Root at edge0_0 (own [conn]); CB-edge u→v (own [conn])
  for every BGP link whose export/import of every route of U u for dst is accepted.
- FromOrigin for every route of U (checked by computation) gives the 2nd half of the requirement.

## Log
- Tue Dec 22 03:07:05 UTC 2026: started (02:58 UTC), plan written
- Tue Dec 22 03:27:37 UTC 2026: Data/Checks build; all computed checks (U closure 42202 routes, block check, WAN check, chains, ...) pass by native_decide in ~40s. Lemmas.lean compiles. Solution.lean in progress.
- Tue Dec 22 03:30:28 UTC 2026: Solution builds (no sorry). Running check.sh.
- Tue Dec 22 03:31:19 UTC 2026: DONE. `./check.sh trial open 20 ReachDespiteFailures` passes: audit ok, comparator
  accepts, uses-cbgraph finds SystemCBGraph.eventuallyStable_chains.

## What is proved (files)
- Data.lean: U closure (semi-naive), CB roots/edges (3990 edges), targets (200 edge routers),
  certificates (findChains, untrusted), and the Bool checks ok1..ok7.
- Checks.lean: `allOk = true` by native_decide (~40 s; library code runs natively).
- Lemmas.lean: FROM-WAN-style policy rejects its prefix list (process_rejectFirst), dropping
  rejected input leaves the step unchanged (step_filter), exports with advertise-inactive,
  mainRib keeps distance-0 routes, localBest keeps each network, candidates are never
  connected routes.
- Solution.lean: the SystemCBGraph `graph` and its verification conditions; the theorem.

## Remarks
- edgeOkB skips connected routes (edge0_0's connected 10.0.0.0/24 is in U but never exported);
  Q has therefore also says the selected route is not a connected route.
- Unifying against `network` can unfold the whole snapshot (max recursion): checks are split
  into named defs ok1..ok7 and lemmas use `rt network i` or a generic `N`.
