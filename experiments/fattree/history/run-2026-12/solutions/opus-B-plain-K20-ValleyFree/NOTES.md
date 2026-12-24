# Notes: FatTree.Plain.K20.valley_free

## Status
**Done.** `./check.sh trial plain 20 ValleyFree` passes (audit, comparator with the Lean kernel,
and `uses-cbgraph.sh`: the theorem depends on `SystemCBGraph.eventuallyStable_chains`).
No sorry, no axioms beyond the permitted ones and `native_decide`'s.

## Log (sandbox clock)
- 11:45 UTC: start; read spec, CB-graph library, router model.
- 11:58: Graph, Steps, Checks compile; the per-router checks pass by native_decide.
- 12:05: Inv.lean done (invariant, candidate analysis, `inv_update`).
- 12:08: Conds.lean done (the three verification conditions).
- 12:09: CB.lean + Solution.lean done; check.sh passes.

## Approach
A `SystemCBGraph` of `network.system` with indices `Idx = conn | route`; the conclusion is
`SystemCBGraph.eventuallyStable_chains` with k = 0 and no failed links (then turned into
`EventuallyStable` by `Fair.fairExcept []`). No induction over time, routers or distances:
connectivity of the CB-graph is the library's chain certificate check (`chainsOk`, by
native_decide), one chain per router along a shortest path from `edge0_0`.

- `Q v conn`: v's main RIB resolves every BGP neighbor's address; at edge0_0 (index 300) it
  also holds its connected route for 10.0.0.0/24. Root at every router (needs nothing).
- `Q v route`: v selects a dst route whose AS-path length is `dist v` (BFS distance to
  edge0_0) and that it may export; every dst route it selects has that length.
  Root at edge0_0 (needs own `conn`); edge u -> v for every BGP link with
  `dist u + 1 = dist v` (needs v's own `conn`).
- Invariant `Inv`: `AllFwd` (library) and every dst route is good: at edge0_0 originated with
  an empty path; elsewhere learned (weight 0, local pref 100, no communities, learned) with an
  AS path that is a walk (`WalkFrom`) of the AS graph ending at edge0_0's AS. The walk
  condition is local per session (`LocalOk`), checked by native_decide.
- Edge VC: the neighbor exports its route (the Batfish peer export policy is the identity,
  proved in `Steps.process_peerExport`), the receiver gets length `dist v`; every candidate
  has length >= `dist v` (walk length >= distance), so `selectBgp_dominant` gives the rest.
- Valley-freedom at edge routers: a walk as long as the start's distance has a tier list fixed
  per AS (`shape`, checked per session); at edge routers it is [], [1,0] or [1,2,1,0].

## Files
- `Graph.lean`: distances, AS index, shapes, `WalkFrom` and its lemmas.
- `Steps.lean`: export-policy identity, `exportRoute_eq`, `importRoute_eq`, `exports_from`,
  `exports_mem'`, `localBest_mem`.
- `Checks.lean`: computed per-router/per-session checks (`allRoutersOk`, native_decide).
- `Update.lean`: unpacking the checks (`facts`, `linkFacts`).
- `Inv.lean`: invariant, `cands_spec`, `update_spec`, `inv_update`.
- `Conds.lean`: `Q`, `conn_update`, `origin_update`, `route_update`.
- `CB.lean`: roots, edges, `graph : SystemCBGraph`, chain certificate `cert_ok`.
- `Solution.lean`: valley-freedom from the shape, and `FatTree.Plain.K20.valley_free`.

## Technical note
`attribute [local irreducible] network` is needed in each module: otherwise elaborating
`network.routers[v]` (bounds checks, defeq of `network.size`) unfolds the model and overflows.
