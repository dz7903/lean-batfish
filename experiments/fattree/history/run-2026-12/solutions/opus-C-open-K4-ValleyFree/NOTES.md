# NOTES — FatTree.Open.K4.valley_free

Start: Thu Dec 10 05:24 UTC 2026. **Status: proved**; `./check.sh trial open 4 ValleyFree`
passes (kernel accepts, CB-graph found: `SystemCBGraph.eventuallyStable`, axioms include
`Crush.crushSorry`; `audit: ok`). Whole build of the folder: ~30 s.

## Approach

Routers by index: `aggr<p>_<i>` = 2p+i, `core<c>` = 8+c, `edge<p>_<x>` = 12+2p+x.

- **Block**: the destination 10.0.0.0/24 (`block`).
- **Interfaces** (`Defs.lean`, `Bmk`, `iface`, `P`): predicates on attributes. A route of
  router `v` for the destination has BGP attributes whose AS path renders as one of a few
  literal strings (e.g. core0: `"4200000100 4200000200"`, edge1_0: four paths through
  aggr1_0/aggr1_1 and core0..3), DOWN (`65000:1`) present or absent, no `no-advertise` /
  `no-export`, not generated, MED 0, and either `receivedFrom = self` (edge0_0) or protocol
  `bgp`, distance 20, routing. edge0_0 also holds its connected route (`Plain0`: no BGP
  attributes, not generated, metric 0). Invariant: `KeepsBlockP block (P v)`.
- **Link conditions by the solver** (`Links.lean`): one `LinkTable` (`table`) with three kinds
  of entries: keep (every link: transfer maps the sender's interface into the receiver's),
  main (links out of edge0_0: `transferMain` of its non-BGP routes), deliver (the 19 CB-edges:
  transfer yields a route of the receiver's interface with the sender's address as next hop).
  `link_classes` proves all 85 entries (44 classes) in ~6–12 s.
- **Origination** (`Vcs.lean`): `route_vc` on edge0_0's redistribution policy (keep + deliver).
- **WAN**: cores' imports from the WAN reject the destination (`rejectsNet`, library check on
  the configuration, `import_none_of_rejects`).
- **Invariant** (`Inv.lean`): `step_blockP` with `BlockRouterP` for every router; structural
  fields from `Facts.lean`.
- **CB-graph** (`Graph.lean`, `Solution.lean`): `SystemCBGraph` with index `conn`/`best`.
  `conn` (root at every router): neighbors' addresses resolve in the main RIB, and edge0_0's
  main RIB has its connected route for the destination. `best`: the router selects a BGP route
  for the destination that it advertises (active in main RIB, or self-originated). Root `best`
  at edge0_0 (own `conn`); edges along `cbEdges` (edge0_0 → aggr0_* → cores → aggr p_* → edges,
  aggr0_0 → edge0_1), own `conn`. Activity of the selected route: all the receiver's routes for
  the destination have distance 20 / metric 0 (interface) and nothing else is in the block.
  Connectivity by `connected` + `native_decide`; conclusion by `SystemCBGraph.eventuallyStable`.
- **Valley-free** (`VF.lean`): a rendering equal to that of a list of AS numbers determines the
  AS path (`AsPath.render_eq_ofList`, proved by hand in `Lemmas.lean` via `splitOn` and
  `Nat.repr_injective`); tiers of the AS numbers checked by `native_decide` (`iface_chk`,
  no route involved).

## Computation used (`native_decide`)
Network size, router indices, hostnames (bridge to the snapshot's configurations), processes
and settings (no OSPF/IS-IS, no aggregates, no add-path, export from BGP RIB, multipath off),
`rejectsNet` of WAN sessions, `stepCheck`, CB-graph connectivity, interface strings ↔ AS lists
and their tiers. Judgment call: the routers' *connected/local routes* (`base`, generated from
interface addresses) are checked by computation: outside the block except edge0_0's server
subnet (which has no BGP attributes, metric 0), all routing with distance/metric 0, and each
neighbor's address in a connected subnet. These are configuration/topology facts; no route
that BGP carries is evaluated.

## Milestones
- 05:40 `Lemmas.lean` compiles.
- 05:45 all link conditions proved by `link_classes`; origination by `route_vc`.
- 05:52 invariant (`Inv.lean`) and CB-graph root/edge lemmas (`Graph.lean`) proved.
- 05:56 `Solution.lean` builds; `check.sh` passes.
- 06:00 `conn` restated on the main RIB only (no computed list of routes); `check.sh` passes.
EOF
date