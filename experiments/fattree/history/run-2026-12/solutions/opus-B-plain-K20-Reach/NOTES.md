# Notes: FatTree.Plain.K20.reach

## Status: PROVED
`./check.sh trial plain 20 Reach` passes: comparator accepts, and `uses-cbgraph.sh` finds
`SystemCBGraph.eventuallyStable`. No `sorry`, no axioms. `native_decide` is used only for
computed checks on the concrete network (`networkB`, `originB`, `size = 500`, `chainsOk`).

## Approach
A `SystemCBGraph` on `network.system` (`Graph.lean`, generic over a network passing the checks).
There are two indices per router:
- `conn`: the main RIB resolves the remote IPs of all the router's BGP sessions (connected
  routes, admin 0, never beaten), and holds the router's base routes for dst.
- `reach`: every best route for dst has AS-path size <= dist(v), and there is one.

dist(v) = dAs(AS of v), read from the AS numbering: edge0_0 = 0, aggr0_* = 1, edge0_x and the
cores = 2, aggr p>0 = 3, edge p>0 = 4.

Invariant: (a) every best route for dst at v is `Good`: it has BGP attributes, empty
communities, is not generated, and its AS path is a `Walk`: dist(v) <= size, there are no
confederation segments, and an AS at position i has dAs + i + 1 <= size. (b) Main-RIB routes
for dst that are not BGP routes are base routes.
Because of (a), a short best path at u (size <= dist u) never contains the AS of a router
farther away, so the neighbor one hop farther away accepts it.

CB-roots: (v, conn) for every v, and (edge0_0, reach) with own [conn]. CB-edges: u -> v with
own [conn] over every session where dist u + 1 = dist v. Connectivity: one chain per target,
found by `findChains` and checked by `chainsOk` (k = 0) with `native_decide`.

## Modules
- `Policy.lean`: the export policy shape (`if call COMMON (returnTrue) then exitAccept else
  exitReject`) accepts and writes nothing (`process_acceptAll`).
- `Transfer.lean`: closed forms of `exportRoute` and `importRoute` under `plain`.
- `Cands.lean`: what `exports` sends, and the structure of `bgpCandidates` (originated
  through `localBest`, plus received routes whose next hop resolves).
- `Step.lean`: the main RIB an update builds, `mem_mainRib_top`, and `localBest_nonempty`.
- `Defs.lean`, `Facts.lean`: definitions, Bool checks (`networkB`, `originB`), and their
  unfolding into facts.
- `Core.lean`: Walk lemmas; every dst candidate is redistributed (`RedistShape`, only at
  dist 0) or imported (`Imp`).
- `VCs.lean`: `inv_update`, `conn_update`, `origin_update`, `link_update`, and
  `select_reach` (dominance by weight or by AS-path length through `selectBgp_dominant`).
- `Graph.lean`: the CB-graph and its connectivity from chains.
- `Solution.lean`: instantiates everything for the k = 20 network.

## Log
- Sat Dec 19 07:24 UTC 2026: started, plan fixed
- 07:37: Policy/Transfer/Cands/Step lemmas compile
- ~07:42: VCs proved (inv, conn, origin root, CB-edge, selection)
- 07:44: Solution builds; check.sh passes
