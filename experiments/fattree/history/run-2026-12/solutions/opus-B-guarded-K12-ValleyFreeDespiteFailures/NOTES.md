# NOTES — FatTree.Guarded.K12.valley_free_despite_failures

Start: Fri Dec 18 08:40 UTC 2026

## Approach
SystemCBGraph of `network.system` with `empty := {}`, indices `conn | route`.
- Inv v x: `KeepsBlock blk1 (U1 v) x ∧ KeepsBlock blk2 (U2 v) x`, where blk1 = {dst},
  blk2 = {dst} ∪ /31 link prefixes, and U1/U2 are computed fixpoints (`blockIter`), checked
  by `Network.blockRouterCheck` (native_decide) and `step_block`.
- Valley-freedom: every dst route of U1 v is valley-free (computed check).
- Q v conn: main RIB is a `mainRib`, containing v's connected link routes (resolves next hops).
- Q v route: some dst route in bgpBest that is active in main or locally originated.
- Roots: (v, conn) for all v; (edge0_0, route) with own [conn].
- Edges: (u, route) -> (v, route) with own [conn], for links where a computed check passes.
- Failures: `eventuallyStable_chains` with k = 5 and chains from `findChains`.

## Milestone 08:57 — computations all pass
- `UA = blockIter network blk 7` is a fixpoint (5690 routes); `blockRouterCheck` passes on all routers.
- All dst routes in U are valley-free (`vfB`); stepCheck, fwdRouterB pass; no multipath.
- 864 of 1728 directed links pass `edgeOk`; `chainsOk roots edges 5` holds for all 72 edge routers.
- Origin (edge0_0, index 108): U has its connected route and the redistributed route only;
  it imports nothing for dst (`noImportOrigin`).
Revision: Inv = KeepsBlock blk U ∧ AllFwd (no second block needed); Q conn says the main RIB
has a route for each of the router's base networks (resolution via AllFwd).

## Milestone 09:04 — proof complete
`./check.sh trial guarded 12 ValleyFreeDespiteFailures`: audit ok, comparator accepts,
uses `SystemCBGraph.eventuallyStable_chains`.

Files:
- `Defs.lean`: computed objects (U fixpoint, valley-free check, CB-graph roots/edges, chains via
  `findChains`, origin checks).
- `Checks.lean`: the checks, by `native_decide`.
- `Lemmas.lean`: generic facts about an update (`localBest_network`, `exports_mem'` for
  locally originated best paths, `bgpCandidates_originated`).
- `Proof.lean`: Inv (`KeepsBlock` + `AllFwd`), Q (`conn`, `route`), the VCs
  (`inv_update`, `conn_update`, `origin_update`, `edge_update`), the `SystemCBGraph` `G`, and
  the requirement from Inv + Q.
- `Solution.lean`: the theorem, from `G.eventuallyStable_chains` with k = 5, F₀ = F.
Nothing remains.
