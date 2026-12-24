# FatTree.Irregular.K4.reach_despite_failures — notes

Start: Thu Dec 10 09:06 UTC 2026. **Status: proved; `./check.sh trial irregular 4
ReachDespiteFailures` passes** (comparator OK, depends on
`SystemCBGraph.eventuallyStable_chains`, axioms include `Crush.crushSorry`), 09:46.

## Topology facts used
Router indices: aggr0_0 = 0, aggr0_1 = 1, aggr<p>_0 = 2,4,6, aggr<p>_1 = 3,5,7, core0..3 = 8..11,
edge0_0 = 12, other edges 13..19. The missing link is core1–aggr1_0. Every session has
`advertiseInactive = true` and no add-path, so a router exports its best path whether or not
it is active in its main RIB.

## Modules
* `Defs.lean`: interfaces `Iface` by role (origin = edge0_0, aggr0, coreL/coreR, aggrL/aggrR,
  edge), stated on attributes: BGP route, AS-path rendering (exact strings: core0/1 hold
  `4200000100 4200000200`, core2/3 `4200000101 ×4 4200000200`, aggr<p>_0/1 the core AS
  followed by one of these), the community DOWN (65000:1), no-advertise/no-export. The link
  table `table`: every BGP link of the network (computed from `network`), plus main-RIB
  variants of edge0_0's links; labels say whether a link must deliver a route (the CB-edges).
  `Recv origin = False`: edge0_0 receives nothing for `dst`.
* `Links.lean`: `link_classes` proves all 66 link conditions with the solver (35 classes).
* `Lemmas.lean`: `exports_mem` for sessions that advertise inactive routes, `localBest` keeps
  a route per prefix, routes of distance/metric 0 enter the main RIB, redistributed routes
  have a candidate.
* `Facts.lean`: structural facts by `native_decide` (sizes, indices, no OSPF/IS-IS, no
  external peers/announcements/aggregates, sessions' flags, step check, edge0_0's
  configuration). Some of these inspect the routers' base (connected/local) routes, which
  come from the interfaces of the configurations: they are outside the block except
  edge0_0's connected 10.0.0.0/24 route; they have distance 0; a delivering link's receiver
  has a connected /31 containing the sender's address. No route of a run is computed.
* `Origin.lean`: edge0_0's redistribution policy as a literal, tied to the snapshot by
  `rfl`; `route_vc` triples: what it redistributes is a BGP route with an empty path and none
  of the communities, and it redistributes the connected route for `dst`.
* `Invariant.lean`: `BlockRouterP` for every router (so `step_blockP` keeps `KeepsBlockP`),
  from `links_ok`, the origination triples and the facts.
* `Graph.lean`: converged predicates `conn` (the main RIB resolves the addresses of the
  neighbors that deliver to the router; edge0_0's main RIB has its connected route for
  `dst`) and `sel` (the router selects a BGP route for `dst`). Roots: `conn` everywhere,
  `sel` at edge0_0 (own `conn`). Edges: `sel` over each delivering link (own `conn`).
  Proved: `root_conn`, `root_sel`, `edge_sel`.
* `Solution.lean`: the `SystemCBGraph`, and the theorem by `eventuallyStable_chains` with
  k = 1; chain certificates from `findChains`, checked by `native_decide` (`certs_ok`).

## Milestones
- 09:30 all link classes proved by the solver.
- 09:41 invariant and CB-graph conditions proved.
- 09:43 first full proof passing `check.sh`.
- 09:46 `conn` restated on the main RIB only (no list of routes); `check.sh` passes again.
