# Notes: FatTree.Tenants.K20.all_destinations

## Status

**Proved**, with a converges-before graph (`SystemCBGraph.eventuallyStable`).
`./check.sh trial tenants 20 AllDestinations` passes: audit, comparator ("Your solution is
okay!"), and `uses-cbgraph.sh` (CBGRAPH-FOUND `LeanBatfish.Theory.SystemCBGraph.eventuallyStable`).

## Approach

One `SystemCBGraph` for each destination `d = serverSubnet p x` (origin `o = edge<p>_<x>`),
built in `Generic.lean` (`graph`, `reach`) from data that `Data.lean` computes (`mkDest p x`)
and checks (`Dest.ok`), proved for the 200 destinations by `native_decide` in
`Checks/P<p>H<h>.lean`. `Solution.lean` puts them together.

- **Invariant** (`Inv`): `KeepsBlock` from `Lemmas/Model/Blocks.lean` with the block
  `(· == d)`. Each router's list `U` of possible routes for `d` is the closure of what
  `blockRouterCheck` asks (`Data.closure`, a worklist with fuel). Kept by updates through
  `step_block` (`inv_update`).
- **Predicates** (`Q`, indexed by `Nat`):
  - 0: a best BGP route for `d` that the router exports (originated by it, or active in its
    main RIB);
  - 1: the main RIB resolves the addresses of all the router's BGP neighbors;
  - 2 (origin only): the connected route for `d` is in its main RIB.
- **Roots**: predicate 1 at every router (`resolvable_after`: connected /31 routes have
  distance 0, BGP candidates ≥ 1 by `bgpCandidates_admin`); predicate 2 at the origin
  (`conn_after`); predicate 0 at the origin from its own 2 (`origin_route`: the network
  statement redistributes the connected route, `localBest_net`, and every BGP candidate of the
  origin for `d` is a route it originates, `origin_cands`).
- **Edges**: predicate 0 from a neighbor's 0 and the router's own 1, along a BFS tree of
  links from the origin (`treeEdges`) on which every route of the sender's `U` is exported and
  imported with the sender's address as next hop (`liveB`); `edge_step` (the selected route is
  active since all routes of the receiver's `U` have the same administrative distance and
  metric, `mem_mainRib_sameKey`).
- **Connectivity**: `chainsOk` with certificates from `Search.findChains`, `k = 0`, through
  `connected_of_chainsOk` with no failed links.
- Conclusion: `SystemCBGraph.eventuallyStable` with targets `(v, 0)` for the edge routers.

### Library gap worked around

`Network.stepCheck` (updates never fail) is **false** for this network: `callOk` rejects
community-set ACLs (`CommunitySetMatchExpr.acl`), which 168 routers' route maps use (`match
community` on a list with several lines). `NoFailure2.lean` and `StepOk2.lean` are copies of
`Lemmas/Policy/NoFailure.lean` and `Lemmas/Model/StepOk.lean` with every declaration suffixed
`2`, where `csmOk2` accepts `.acl` (all its lines must pass) and `csm_ok2` proves that case.
`GlobalCheck.lean` proves `stepCheck2` and other destination-independent facts (`globalB`) by
`native_decide`.

## Costs

Destination checks: ~20 s each (closure in the interpreter, checks native); the 40 check
modules build in parallel in about 5 minutes on 16 cores.

## Log

- 10:07 (date): started.
- 10:35 (date): stepCheck problem found and fixed with `NoFailure2`/`StepOk2`; the 200
  destination checks passed.
- 10:41 (date): `Generic.lean` complete; `Solution.lean` builds.
- 10:42 (date): `./check.sh trial tenants 20 AllDestinations` passes.
- 10:44 (date): replaced the `partial def`s (closure, BFS, `defaultNamesIn2`) with
  fuel-bounded loops / the library's `defaultNames`, to stay clear of opaque implementations;
  rebuilt; `check.sh` passes again (10:49).
