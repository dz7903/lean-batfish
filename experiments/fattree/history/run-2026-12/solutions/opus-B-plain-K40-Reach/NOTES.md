# NOTES — FatTree.Plain.K40.reach

Start: Tue Dec 22 19:21 UTC 2026

## Approach
SystemCBGraph with indices `conn` (next hops of all sessions resolve; origin's connected
10.0.0.0/24 route in main) and `sel` (router selects a dst route, every selected dst route has
AS-path length ≤ BFS distance to edge0_0).
Invariant: AllFwd; dst routes of main are base routes or best BGP routes; every best dst route
has a "valid" AS path (each AS at distance ≤ its position from the end) of length ≥ own distance.
Roots: conn at every router (free), sel at the origin (own conn). Edges: parent → child along BFS
tree (own conn). Connectivity: chainsOk with k = 0 (certificate from findChains), then
`eventuallyStable`. Network facts are Bool checks discharged by native_decide.
Tue Dec 22 19:29:41 UTC 2026

## Progress
- Defs.lean (definitions, Bool checks), Compute.lean (BFS parameters): checks pass on k4.
- Export.lean: generated export policy accepts unchanged (proved by evaluation), exports = exports
  of best paths, pre/post-export and import facts. DONE
- Core.lean, Update.lean: check unpacking, candidate origin analysis (`cand_dst`), `cand_good`. DONE
Tue Dec 22 19:39:58 UTC 2026
- Conditions.lean: invariant preserved (`inv_step`), CB-roots (`conn_step`, `sel_origin`),
  CB-edge (`sel_edge`). DONE
- Graph.lean: `cbGraph : SystemCBGraph network.system (Quiet N) Idx {}` and the generic
  theorem `reach_of_checks`, concluded from `SystemCBGraph.eventuallyStable`; connectivity
  from `connected_of_chainsOk` (k = 0) with certificates from `findChains`. DONE
- Solution.lean: K40 instance; three `native_decide` checks (origin index, `allChecks`,
  `chainsCheck`). Builds in ~2 min. Also checked on k4 (scratch, outside the folder).
- `./check.sh trial plain 40 Reach`: audit ok, comparator accepts, CB-graph found. COMPLETE.

## What remains
Nothing. No sorry, no axioms beyond propext/Quot.sound/Classical.choice and native_decide's.
Tue Dec 22 19:46:47 UTC 2026
