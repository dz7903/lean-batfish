# Notes: FatTree.Guarded.K40.valley_free

- start: Wed Dec 23 11:13 UTC 2026

## Approach
A `SystemCBGraph` of the network (`Graph.lean`, `FatTree.Trial.graph`), concluded with
`SystemCBGraph.eventuallyStable`. Generic in the network `N` and a computed plan `P`, under one
Boolean check `allOk N P` (proved for the 40-pod network by `native_decide`).

- Block = the destination prefix 10.0.0.0/24. `possible N` (Possible.lean) computes, by a
  fixpoint of origination and export/import over each session, the routes for the destination
  each router may hold (`P.u v`).
- Invariant `Inv v x`: `KeepsBlock block (P.u v) x` (library `step_block`, checked by
  `Network.blockRouterCheck`), `AllFwd x` (`step_fwd`), main RIB has routing routes only.
- Converged predicates (`Idx`): `conn` (main RIB resolves the next hops of the routes the
  router may learn), `dstMain` (origin's main RIB has a route for dst), `best` (router selects
  a route for dst that it exports: active in its main RIB, or self-originated).
- CB-roots: `conn` at every router; `dstMain` at edge0_0; `best` at edge0_0 given `dstMain`.
- CB-edges: `best` over each edge of a BFS tree (over BGP sessions) from edge0_0, given the
  receiver's own `conn`. Connectivity: one chain per router, checked by `chainsOk` (k = 0)
  and `connected_of_chainsOk`.
- Valley-freeness: every route of `P.u v` for dst is checked valley-free (`valleyFreeB`);
  the invariant puts every selected route in `P.u v`.

## Files
- Possible.lean: the fixpoint `possible`.
- Plan.lean: the plan (`plan`), the checks (`allOk`), roots/edges of the CB-graph.
- Lemmas.lean: facts about one update (exports of self-originated routes, localBest,
  origination candidates, uniqueness of best paths per prefix).
- Graph.lean: the CB-graph and `valley_free_of_ok`.
- Solution.lean: `allOk` for k40 by `native_decide`, and the theorem.

## Progress
- 11:35 Plan.lean checks pass on k4.
- 11:31 (clock) Graph.lean: generic theorem `valley_free_of_ok` compiles with no sorry.
- 11:32 k4 and k12 instances proved end to end (Test4/Test12 scratch files, 0.6 s / 9 s).
- 11:39 k40 Solution built (native_decide of allOk ≈ 283 s); `./check.sh trial guarded 40 ValleyFree`
  passes: audit ok, comparator accepts, uses `SystemCBGraph.eventuallyStable`.
- Wed Dec 23 11:41:08 UTC 2026 DONE. Nothing remains; scratch files (Explore*/Test*) removed.
