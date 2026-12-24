# NOTES — FatTree.Irregular.K12.reach_despite_failures

Start: Sat Dec 19 00:23 UTC 2026

## Approach
1. Invariant (block = the destination 10.0.0.0/24): every router keeps its dst routes in a
   computed universe `U` (fixpoint of export/import, `Universe.lean`), via the library's
   `step_block` + `blockRouterCheck` (native_decide). Plus: every bgpBest route has protocol bgp/ibgp.
2. Every update result has `main = mainRib (base ++ ...)`, so connected routes (admin 0) are in
   main: next hops resolve; edge0_0 redistributes its connected 10.0.0.0/24.
3. One-step liveness: if neighbor k (fresh link) eventually always selects a dst route, and every
   dst route of U_k exports+imports to i with a resolvable next hop (checked), then i eventually
   always selects one. All sessions are advertise-inactive, no add-path, no multipath.
4. Each edge router has >= 6 pairwise link-disjoint chains from edge0_0 (pod 0: via aggr0_i;
   other pods: edge0_0-aggr0_i-core c-aggr p_i-edge, choosing a core whose links exist —
   17 core-aggr links are missing but at most one per group). At most 5 failed links hit at most
   5 chains (pigeonhole), so one chain is fully fresh.

## Status
- Sat Dec 19 00:41 UTC 2026: computational checks all pass (U fixpoint ~7 s; edges/chains ~9 s).
- Sat Dec 19 00:49 UTC 2026: **complete.** `Solution.lean` proves the theorem with no sorry;
  `./check.sh trial irregular 12 ReachDespiteFailures` reports "Your solution is okay!".
  Nothing remains.

## Modules
- `Universe.lean`: block `blk` (= dst) and universe `U` (fixpoint over export/import/redistribution).
- `Checks.lean`: Bool checks — `linkOkB` (every BGP dst route of U at the sender is exported,
  imported as a dst route, with a next hop covered by a distance-0 connected base route),
  `chainsFor`/`chainsCheck`/`edgesCheck` (>= 6 pairwise link-disjoint valid chains from edge0_0
  for every edge router), `originCheck`, `routerCheck`.
- `Facts.lean`: the checks by `native_decide` (plus `stepCheck`, `blockRouterCheck` for all routers).
- `Generic.lean`: library-level lemmas (distance-0 route is in `mainRib`, `localBest` keeps a
  route per network, exports with advertise-inactive, candidates are BGP-protocol routes).
- `Local.lean`, `Steps.lean`: invariant `Inv`, `StateOk`, `sel_update`, `sel_origin`.
- `Run.lean`: persistence along a schedule, freshness, chain induction, pigeonhole on failures.

Tip: `network` must be made `[local irreducible]` in proof modules; otherwise elaborating
`network.routers[i]` with `i : Fin network.size` unfolds the whole snapshot (max recursion).
