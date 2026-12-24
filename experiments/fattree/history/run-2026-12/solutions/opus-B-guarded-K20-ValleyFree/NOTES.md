# Notes: FatTree.Guarded.K20.valley_free

- Mon Dec 21 20:16 UTC 2026: started.
- 20:40 UTC: generic proof done (`Lemmas.lean`, `Graph.lean`, `Proofs.lean`).
- 20:52 UTC: data computed (`KData.lean`), checks pass by `native_decide`;
  `./check.sh trial guarded 20 ValleyFree` accepts it ("Your solution is okay!",
  "the proof uses a CB-graph"; it concludes with `SystemCBGraph.eventuallyStable`).
- 20:54 UTC: warnings cleaned, check rerun: still accepted. **Done; nothing remains.**

## Approach

A `SystemCBGraph` on `network.system` (`Trial.cbGraph`, `Proofs.lean`). Its indices are `Bool`s:
`false` = *conn* (the router's main RIB holds the connected routes its BGP next hops resolve
through, and for the origin the connected 10.0.0.0/24), `true` = *sel* (the router selects a
BGP route for `dst`, which is not a connected route and which the router exports: it originated it or the route is
active in its main RIB).

- **Invariant**: `KeepsBlock` for the block `{dst}` with finite route sets `U v`, which hold every
  route for dst that router `v` can ever have. Kept by `step_block`, with
  `blockRouterCheck` checked by computation. `U` is computed in `KData.lean` by a semi-naive
  fixpoint of originations and export/import over every session (42202 routes; edge routers
  hold 200, because the sets also include the `exportMainRibRoute` variants that the block check asks for).
- **Valley-free part**: every route of `U v` for dst passes `vfB` (a boolean `pathTiers` +
  `UpThenDown` test, proved sound in `vf_of`). Because the invariant holds at all times, the
  requirement's second half follows from it.
- **Reach part**: CB-roots: *conn* at every router (`conn_step`: connected routes have
  distance/metric 0, so they stay in the main RIB) and *sel* at edge0_0, which needs its own
  *conn* (`origin_step`: it redistributes 10.0.0.0/24; candidates are BGP routes, so its best
  path is the BGP route it originated, which Cisco exports from the BGP RIB). CB-edges: on every
  session `u → v` that passes `edgeCheck` (4000 of them), *sel*@u ∧ *conn*@v ⇒ *sel*@v
  (`edge_step`). The export/import of every `U u` route over the link gives a route for dst
  whose next hop `v` resolves. That route becomes a candidate, so `selectBgp` selects some best
  path. It is active because every route of `U v` for dst has the same main-RIB key, there is
  no multipath, and no other source in the block.
- **Connectivity**: `(v, sel) ∈ closure roots edges 8` for every `v` (computed), giving `Connected`
  by `connected_of_mem_closure`.
- All the checks are one boolean `allChecksAt network data 300 8` (router 300 = edge0_0),
  proved by `native_decide` (about 1 min at build).

## Files

- `Lemmas.lean`: general lemmas about one update (localBest keeps networks, import/redistribute
  protocols, `exports_mem'`, main-RIB membership, originated candidates).
- `Graph.lean`: definitions: invariant, predicates, checks, roots/edges, `allChecks`.
- `Proofs.lean`: verification conditions and `valley_free_of` (generic in the network).
- `KData.lean`: the computed data for k = 20.
- `Solution.lean`: the theorem.
