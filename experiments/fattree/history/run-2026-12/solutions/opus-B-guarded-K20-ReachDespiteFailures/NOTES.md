# NOTES — FatTree.Guarded.K20.reach_despite_failures

## Status: PROVED
`./check.sh trial guarded 20 ReachDespiteFailures` → "Your solution is okay!", "the proof uses a
CB-graph" (via `SystemCBGraph.eventuallyStable_chains`). Build of the solution ≈ 45 s.

## Timeline
- Sun Dec 20 23:05 UTC 2026: start; read the spec, CB-graph library and lemmas.
- 23:19: generic helper lemmas (`Lemmas.lean`) and invariant/`conn` parts of the graph compile.
- 23:35: whole generic CB-graph + conclusion (`Graph.lean`) compiles; route-set fixpoint works.
- 23:50: fixed failing chains (edge0_0's connected route in its `U` blocked its out-edges).
- 23:54: Solution builds; check.sh passes.
- 23:56: final check after cleanup passes.

## Files
- `Lemmas.lean`: helper facts about one update: `exports_mem'` (export of a best path
  kept for export, also locally originated ones), `mem_mainRib_of_best`, `localBest_network`,
  `bgpCandidates_orig` (a redistributed route yields a candidate of its network).
- `Graph.lean`: generic over any network `N`, route sets `U`, origin `o`, edge list:
  - indices `Idx.conn | Idx.dst`;
  - `Inv v X := KeepsBlock blk (U v) X` (every route for dst a router holds is in `U v`),
    preserved by `step_block` + `Network.blockRouterCheck`;
  - `Q v conn X`: main RIB is a `mainRib` and contains the connected routes (`base0`);
    CB-root at every router (no own predicates);
  - `Q v dst X`: some best path for dst that the router keeps for export (active in main,
    or locally originated with `exportBgpFromBgpRib`), and not a distance-0 routing route;
    CB-root at the origin (own: conn); CB-edges over BGP sessions (own: conn);
  - VCs proved from Boolean checks (`Checks`, `allChecks`): `stepCheck`, router indices,
    block checks, `destB` (every route of `U v` for dst kept for export), `originB`,
    `edgeB` (export+import succeed and next hop resolves via a connected route, for every
    route of `U src` for dst that could be a best path), `adminB` (for `bgpCandidates_admin`);
  - `reach_of_checks`: conclusion by `SystemCBGraph.eventuallyStable_chains` with targets =
    the edge routers, `k + 1` link-disjoint chains checked by `chainsOk`; failures handled by
    the chains (`bothWays F` ⊆ links of `F`, no self-links by `noSelfB`).
- `Data.lean`: `U` for the k=20 guarded network: untrusted fixpoint over exports/imports
  (sizes: 2 at pod-0 aggrs, 20 at other aggrs, 200 at edge routers, 2 at edge0_0 and cores).
  CB-edges = candidate session edges filtered by `edgeB` (4000 edges). Chains found by the
  library's `findChains` (untrusted), checked by `chainsOk`.
- `Solution.lean`: `native_decide` of `allChecks network U origin 9`, then
  `reach_of_allChecks`.

## Remaining
Nothing. (Scratch evaluation files were deleted; no `#eval` remains in the folder.)
