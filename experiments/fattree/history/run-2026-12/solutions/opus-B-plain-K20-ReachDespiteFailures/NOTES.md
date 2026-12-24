# NOTES — FatTree.Plain.K20.reach_despite_failures

Started: Sat Dec 19 08:14:25 UTC 2026

## Plan
SystemCBGraph over `network.system`, conclusion via `SystemCBGraph.eventuallyStable_chains`
with k = 9, F₀ = F, failed links `bothWays F`.
- Inv: every dst route a router holds has an AS path that is "distance-decreasing" (the AS at
  position j belongs to a router at full-graph distance ≤ |path|-1-j from edge0_0) and is at
  least as long as the router's distance.
- Q: a "connected" predicate (root, any update) and a "selected" predicate (a best dst route,
  active, with AS-path length ≤ distance).
- Chains: 10 link-disjoint shortest paths to each edge router (via its 10 aggregation routers).

## Progress
- (by 08:27) `AcceptAll.lean` (export policies accept unchanged), `Transfer.lean` (export+import of
  a route: attributes of the result; success when no loop), `Exports.lean` proved.
- 08:27 `Defs.lean`: distances (BFS), `GoodAt`/`Inv`/`Q`, roots/edges, Bool checks `allB`.
  On K20 `allB`, `stepCheck` and `chainsOk` (k = 9, 10 chains per edge router) all evaluate to
  true (~50 s interpreted).
- 08:32 `Facts.lean`, `Step.lean` (update decomposed), `Origin.lean`, `Cands.lean` (every
  destination candidate is good; which they are) proved.
- 08:37 `VCs.lean` (inv_update, root conn, root sel at edge0_0), `Edge.lean` (edge VC:
  shortest-path dominance), `Graph.lean` (`SystemCBGraph`, generic `reach_of_checks` via
  `eventuallyStable_chains`) all proved, no sorry. Same proof checked on K4 (k = 1).
  `Solution.lean` instantiates with K20 and three `native_decide` checks; building.

## Module map
- `AcceptAll`: the generated peer export policies accept routes unchanged.
- `Transfer`: export over eBGP + import: AS path = sender AS :: path, weight 0, LP 100,
  learned; and success when the receiver's AS is not on the path.
- `Exports`: what a router sends (best paths only, here).
- `Defs`/`Facts`: distances, invariant `Inv` (every dst route is `GoodAt`), predicates
  `Q conn` / `Q sel`, roots/edges, Bool checks `allB` and their meaning.
- `Step`, `Origin`, `Cands`: an update decomposed; every dst candidate is good, and at
  edge0_0 only the originated route, elsewhere imports from a neighbor's best path.
- `VCs`, `Edge`: the four verification conditions. `Graph`: the CB-graph; the theorem
  from `SystemCBGraph.eventuallyStable_chains` with certificates from `findChains` checked
  by `chainsOk`.

## Result
- 08:43 DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds (~7 min, mostly
  the three `native_decide` checks on the K20 model), and `./check.sh trial plain 20
  ReachDespiteFailures` passes: audit ok, comparator ("Your solution is okay!", Lean kernel
  accepts), CB-graph found (`SystemCBGraph.eventuallyStable_chains` via
  `FatTreeRF.reach_of_checks`). No sorry, no axioms beyond the permitted ones.
- Nothing remains.
