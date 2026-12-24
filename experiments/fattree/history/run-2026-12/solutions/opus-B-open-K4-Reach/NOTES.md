# FatTree.Open.K4.reach — notes

## Status
**Proved.** `./check.sh trial open 4 Reach` passes: audit ok, comparator accepts, and the
theorem depends on `SystemCBGraph.eventuallyStable`. No sorry, no axioms beyond the allowed
ones and native_decide's.

## Approach
A `SystemCBGraph` of `network.system` with `Adm = Open network`, `empty = {}`
(`Solution.lean`, `Proof.G`); the conclusion is `SystemCBGraph.eventuallyStable` with targets
`(v, sel)` for all 20 routers.

- **Invariant** (`Graph.lean`, `Inv`): `KeepsBlock` for the block {10.0.0.0/24} with a computed
  finite set `U v` of routes per router (`Defs.lean`: fixpoint of origination/export/import),
  checked by `Network.blockRouterCheck` with an empty menu (library `step_block`);
  `AllFwd` (library `step_fwd`); best paths are BGP-protocol or non-routing routes (`Kind`).
- **The WAN** may announce dst with any attributes. The cores' FROM-WAN policy starts with
  "deny prefix-list INTERNAL" (contains dst): `importRoute_rejects` proves symbolically that
  any announcement for dst is refused, so an update equals the update on the input without
  dst announcements (`step_filter`), to which `step_block` applies with an empty menu.
- **Predicates** `Q v conn` (the main RIB has, for each connected route, a usable route of the
  same prefix → next hops on links resolve) and `Q v sel` (selects a dst route that it sends:
  active in main, or own route with exportBgpFromBgpRib).
- **Roots**: `conn` at each router (`root_conn`); `sel` at edge0_0 with own `conn`
  (`root_sel`: the connected 10.0.0.0/24 route is redistributed, survives localBest/evict, so
  the RIB selects a dst route; it is edge0_0's own by `U`).
- **Edges** (`edge_sel`): every link u→v (v ≠ edge0_0) where every route in `U u` the BGP
  RIB can select is exported, imported and has a next hop covered by a connected route of v
  (`linkB`, computed). Own `conn`. The selected route enters the main RIB (only BGP routes
  for dst at v ≠ edge0_0), so it is active and sent on.
- **Requirement**: Selects from `Q v sel`; FromOrigin because every route in `U v` passes
  `fromOriginB` (computed).
- Connectivity of the graph and all per-router checks by `native_decide`
  (`routersB_eq`, `edges_ok`, `connected_ok`).

## Files
Defs.lean (computations, checks), Lemmas.lean (policy rejection, input filter, exports,
localBest, candidate kinds), Graph.lean (invariant, predicates, roots/edges, update_spec),
VCs.lean (root_conn, root_sel, edge_sel), Solution.lean (G and the theorem).

## Log
- 03:39 UTC: Defs + Lemmas (policy rejection, input filter) compile.
- 03:45 UTC: all VCs and Solution compile.
- 03:46 UTC: ./check.sh trial open 4 Reach passes (exit 0).
