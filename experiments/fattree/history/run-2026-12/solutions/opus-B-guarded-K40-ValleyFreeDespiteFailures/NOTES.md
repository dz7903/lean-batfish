# NOTES — FatTree.Guarded.K40.valley_free_despite_failures

- start: Wed Dec 23 16:38:01 UTC 2026

## Approach

A `SystemCBGraph` of `network.system` (`Trial.cbGraph`, `Proof.lean`), concluded by
`SystemCBGraph.eventuallyStable_chains` with k = 19 (`Trial.stable`).

- **Invariant** (`Inv`): `KeepsBlock (· == dst) (U i)` (Blocks.lean, kept by `step_block`) and
  `AllFwd` (Usable.lean, kept by `step_fwd`). `U i` is the list of routes for the destination
  router `i` may hold, computed (`Compute.lean`, `Utab`) as a semi-naive fixpoint of what the
  policies let through (export, import, redistribution); `blockRouterCheck` validates it.
- **Predicates** (`Q`):
  - `conn`: the main RIB resolves the addresses of the router's BGP neighbours and holds its
    base routes for the destination (only edge0_0 has one: the connected 10.0.0.0/24);
  - `has`: the router selects a BGP route for dst (`bgpBest`) with BGP attributes that it exports
    (active in the main RIB, or originated by itself with `exportBgpFromBgpRib`).
- **Roots**: `conn` at every router (own: none); `has` at edge0_0 (own: `conn`, redistribution
  of the connected route).
- **Edges**: `has` src → `has` dst (own: `conn`) over every link where every BGP route of
  `U src` for dst is exported and imported with a next hop among dst's neighbour addresses
  (`linkOk`): 32000 CB-edges.
- **Chains**: every edge router gets 20 link-disjoint chains (`certF`, untrusted, checked by
  `chainsOk`): edge0_0 → aggr0_i → core(group i) → aggr p_i → edge p_x (or edge0_0 → aggr0_i →
  edge0_x in pod 0; edge0_0 itself: its root). Any 19 failed links miss one of them.
- **Requirement**: `has` at every edge router gives a selected route; every selected route is
  in `U i`, all of whose routes for dst are valley-free (`vfB`, computed with an arithmetic AS →
  tier map `tm`, checked against `tierOfAs` on every AS occurring in `U`).

The verification conditions are proved in `Proof.lean` for *any* network passing the boolean
checks `allChecks` (Compute.lean); `Solution.lean` evaluates `allChecks network certF` with one
`native_decide` (about 5 minutes: computing `U`, the CB-edges and `blockRouterCheck`).

## Files

- `Compute.lean`: computed data (U, CB-graph lists, certificates, checks).
- `Lemmas.lean`: generic lemmas on a router's update (`localBest_cover`, `exports_mem'`,
  `step_main_split`, `upThenDown_of`).
- `Proof.lean`: the CB-graph, its verification conditions, the requirement, `stable`.
- `Solution.lean`: the theorem.

## Log

- 17:10 (`date`): Lemmas.lean and Proof.lean compile, no sorry.
- ~17:40: all checks evaluated true on the 40-pod network (by `#eval`, scratch module since
  removed): U has 656802 routes, 32000 CB-edges, 800 targets with 20 disjoint chains each.
- 18:08 (`date`): DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds (the
  `native_decide` takes about 2 minutes), and `./check.sh trial guarded 40 ValleyFreeDespiteFailures`
  passes: audit ok, comparator "Your solution is okay!", CB-graph found
  (`SystemCBGraph.eventuallyStable_chains` via `Trial.stable`). Nothing remains.

## Pitfalls met

- `lake env lean` does not load the precompiled libraries, so the evaluation is interpreted and
  very slow; test computations in a module built by `lake build` instead.
- In a function of `N`, a term like `edgesL N` inside a lambda is recomputed at each call; pass
  it as an argument (`chainsAll`).
- `findChains` (BFS per chain) was too slow for 800 targets; `certF` builds the chains from
  the shape of the CB-graph in a fraction of a second.
