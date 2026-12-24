# NOTES — FatTree.Plain.K4.reach_despite_failures

- start: Wed Dec  9 17:54 UTC 2026

## Approach
SystemCBGraph with index `Idx = conn | route`, concluded by `SystemCBGraph.eventuallyStable_chains`
(k = 1, two link-disjoint chains per edge router, certificates found by `findChains`, checked by
`chainsOk` with native_decide).
- Inv v = `KeepsBlock blk (U v)`: every route for dst is one of the precomputed `U v` (all simple
  AS paths, ~36k routes total; `Defs.lean`). Kept by `step_block` + `blockRouterCheck` (native_decide).
- Q v conn: the next hops of v's sessions resolve in its main RIB (and at edge0_0 its connected
  route for dst is in main). CB-root at every router.
- Q v route: bgpBest has a dst route that is exported (active, or self-originated), every bgpBest
  dst route is in `G v` (routes of U v with AS path length ≤ dist v), main dst routes in `Gm v`.
  Root at edge0_0 (own conn), CB-edges u→v for links with dist v = dist u + 1 (own conn).
- Computed checks in `Checks.lean` (all pass, ~60 s).
- date: Wed Dec  9 18:07 UTC 2026 — Defs + Checks build.

## Status: DONE — proved, `./check.sh trial plain 4 ReachDespiteFailures` passes
- date: Wed Dec  9 18:16:48 UTC 2026 — full proof accepted (audit ok, comparator ok, uses
  `SystemCBGraph.eventuallyStable_chains`).

## Files
- `Defs.lean`: block `blk` of dst, the route sets `U` (layered closure under
  export/import/origination; 36,510 routes), `dist`, good sets `G`, `Gm`.
- `Checks.lean`: Boolean checks per router, proved by native_decide (~60 s):
  `stepCheck`, `blockRouterCheck` with U, dominance of good routes (`prefCmp`), link facts
  (receivedFrom = session remote IP; good routes of a closer neighbor import as good routes),
  origin facts.
- `Facts.lean`: checks unpacked into per-router statements.
- `Lemmas.lean`: generic lemmas (`mem_mainRib_of_min`, `localBest_cover`, `exports_mem'` for
  self-originated routes, `mem_recvFrom`).
- `Graph.lean`: Inv, Q, roots, edges. `Steps.lean`: the verification conditions
  (`inv_update'`, `conn_update`, `origin_update`, `edge_update`).
- `Solution.lean`: `CB.graph : SystemCBGraph`, chain certificates (`findChains`, checked with
  `chainsOk` by native_decide), the theorem.

## Key argument for a CB-edge u→v (dist v = dist u + 1)
u's best path r is good (AS path ≤ dist u, so it cannot contain v's AS); v imports it as a good
route z; some candidate y has z's source (`bgpCandidates_mem`); y is good because routes with
that source only come over the link from u, whose sends are all good once u converged; good
routes beat every other route of U v by `prefCmp` (checked), so all best paths are good
(`selectBgp_dominant`), and a good best path is active in the main RIB.
