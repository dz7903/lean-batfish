# FatTree.Guarded.K4.reach — notes

Wed Dec  9 22:58:20 UTC 2026: start (22:53 UTC). Explored the spec, CB-graph library and lemmas.

## Approach
SystemCBGraph of `network.system` with `Adm = Quiet`, conclusion from `SystemCBGraph.eventuallyStable`.
- Block = {dst}. `U v`: all routes for dst that router v can ever hold, computed as a fixpoint
  of export/import/redistribution (`Network.blockRouterCheck` passes for every router).
- Inv v x := KeepsBlock blk (U v) x ∧ AllFwd x  (kept by `step_block`, `step_fwd`, `update_ok`).
- Predicates (I = Nat):
  - 0 "next hops of U v resolve in x.main" — CB-root at every router (connected routes, AllFwd).
  - 2 "x.main has a routing dst route" — CB-root at edge0_0 (its connected route).
  - 1 "x.bgpBest has a dst route, exportable (originated by self or active in main), not a
    low-admin routing route" — root at edge0_0 (own [2]); edges src→v (own [0]) where computed
    checks show the export/import of every U-route of src lands in U v.
- Connectivity: `connected_of_chainsOk` with k = 0.

## Status
Wed Dec  9 23:06:37 UTC 2026: **DONE.** `./check.sh trial guarded 4 Reach` passes (audit ok, comparator accepts,
CB-graph found: `SystemCBGraph.eventuallyStable`).

Files:
- `Checks.lean`: block, `U` (fixpoint), CB-roots/edges, Boolean checks proved by `native_decide`
  (stepCheck, blockRouterCheck for all routers, fwdRouterB, per-router admin/multipath facts,
  resolution through connected routes, origin facts, edge checks, chainsOk with k = 0).
- `Lemmas.lean`: `exports_mem'` (export of an originated best path), `localBest_network`,
  `mainRib_nonRouting`, `bgpCandidates_originated`.
- `Solution.lean`: Inv/Q, `root0`, `root2`, `root1`, `edge1`, `cbGraph`, `reach`.

Key points: `edge0_0`'s selected route is its own (receivedFrom self, not active in main as it is
non-routing), hence `exports_mem'`; the connected route (admin 0) is excluded from BGP
candidates by `bgpCandidates_admin`; elsewhere the selected route is active because the only
routes for dst offered to the main RIB are BGP best paths (`step_main_block`, no multipath).
Nothing remains.
