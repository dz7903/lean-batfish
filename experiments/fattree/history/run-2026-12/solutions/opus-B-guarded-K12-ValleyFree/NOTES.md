# Notes: FatTree.Guarded.K12.valley_free

## Approach
SystemCBGraph on `network.system`, conclusion from `SystemCBGraph.eventuallyStable`.

* Invariant (`Inv v x`): `KeepsBlock blk (U v) x` with `blk = (· == dst)`; `U v` is a table of
  every route for the destination router `v` may hold, computed as a closure (`Defs.table`),
  verified closed with the library check `Network.blockRouterCheck` (native_decide) and
  `step_block`.
* Predicates: `conn` (own main RIB resolves its BGP neighbors' addresses), `orig` (edge0_0's
  main RIB holds its connected route for the destination), `has` (router has a best BGP route
  for dst that it exports: active, or self-originated).
* Roots: `conn` at every router; `orig` and `has` (own [orig]) at edge0_0.
* Edges: `has` at sender -> `has` at receiver (own [conn]) over every link that passes
  `edgeOkB` (every route of U sender is exported and imported with a resolvable next hop).
* Valley-free: every route of `U v` for dst is checked valley-free by computation.

## Log
Fri Dec 18 08:08:48 UTC 2026
- explored; all computed checks (blockRouterCheck, stepCheck, routerOkB, connOkB, originOkB, otherOkB, edges) pass
- Fri Dec 18 08:19:03 UTC 2026: DONE. `./check.sh trial guarded 12 ValleyFree` passes (audit, comparator, CB-graph found:
  `SystemCBGraph.eventuallyStable`).

## Files
* `Defs.lean`: computed table `U` (closure of what each router may hold for dst), the
  Bool checks (`edgeOkB`, `routerOkB`, `connOkB`, `originOkB`, `otherOkB`, `vfB`), the
  roots/edges (`rootsOf`, `edgesOf`) and `checksB`, which bundles every check (the chain
  certificates `chainsOk`/`findChains` with k = 0 give connectivity).
* `Lemmas.lean`: generic facts missing from the library (`localBest_network`,
  `exports_mem'` for self-originated best paths, `mem_mainRib_of_zero`,
  `exposed_of_multipath`, `bgpCandidates_originated`).
* `Proof.lean`: for any network `N` with `checksB N o = true`: `cbGraph` (a
  `SystemCBGraph`) and `valley_free_of` (via `SystemCBGraph.eventuallyStable`).
* `Solution.lean`: `checksB network e0F = true` by `native_decide`, then the theorem.

## What remains
Nothing.
