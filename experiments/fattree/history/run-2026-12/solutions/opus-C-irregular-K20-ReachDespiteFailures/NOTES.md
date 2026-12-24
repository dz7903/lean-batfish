# NOTES — FatTree.Irregular.K20.reach_despite_failures

**Status: proved.** `./check.sh trial irregular 20 ReachDespiteFailures` passes: audit ok,
comparator accepts the proof, it uses a CB-graph (`SystemCBGraph.eventuallyStable_chains`), and
its axioms include `Crush.crushSorry`.

## Timeline
- date: Tue Dec 22 10:34 UTC 2026 — start. Read the library (CBGraph, Smt).
- date: Tue Dec 22 10:51 UTC 2026 — both link tables (keep: 7848 links in 125 classes; deliver:
  3919 links in 103 classes) proved by `link_classes` with z3 (~45 s and ~35 s).
- date: Tue Dec 22 11:07 UTC 2026 — proved the structural checks (`Facts`), `blockRouter` and
  `inv_update` (every update keeps the invariant), the `conn` root (`conn_update`), and the
  `sel` root at edge0_0 (`sel_origin`).
- date: Tue Dec 22 11:13 UTC 2026 — proved the CB-edge (`sel_edge`), the graph, the chains, and
  the theorem. `check.sh` passes.

## Approach
- **Block**: the destination prefix 10.0.0.0/24 (`Defs.block`).
- **Roles** (`Defs.role`, from hostnames): origin (`edge0_0`), other edge routers, aggregation
  routers of pod 0 (`aggr0`), other aggregation routers (`aggr`), and cores.
- **Interfaces** (`Defs.P`): predicates on attributes. AS-path renderings are matched by regexes
  (`reA0` = `^4200000200$`, `reC` = `^(420000010[0-9] )+4200000200$`,
  `reA` = `^42001000[0-9][0-9] (420000010[0-9] )+4200000200$`). The predicates also fix
  membership of 65000:1 (DOWN), no-export and no-advertise, and the `bgp`/`generated`/`nonRouting`
  fields. Edge routers: any non-generated BGP route. edge0_0: empty path, no DOWN, not generated.
  `PIn` is what a router may receive from neighbors; for edge0_0 that is nothing.
- **Solver VCs** (`Vcs.lean`):
  - `keep_vc` (`link_classes` on `keepTable`, every BGP link): the transfer keeps a route of the
    sender's interface within the receiver's `PIn`. Includes main-RIB (`transferMain`) links from
    edge0_0.
  - `deliver_vc` (`link_classes` on `deliverTable`, links edge0_0→aggr0, aggr0→core,
    aggr0→edge0_x, core→aggr, aggr→edge): a route of the interface with BGP attributes gets
    through, with the sender's address as next hop.
  - `orig_vc`, `orig_some` (`route_vc` on `Bgp.redistribute` with edge0_0's redistribution
    policy): redistribution stays in edge0_0's interface and is its own (`receivedFrom = self`),
    and the connected subnet is redistributed. In `orig_some`, after `route_vc_prepare` one goal
    is `∃ z, x = z`, closed by `⟨_, rfl⟩`. The other goals go to `crush`.
- **Invariant** (`Inv.lean`): `KeepsBlockP block (P (role v))`, kept by `step_blockP` with
  `BlockRouterP`. Its `send` field comes from `keep_vc`, and the `origination` field from
  `orig_vc` (other routers' interfaces contain only BGP routes, which are never redistributed).
- **CB-graph** (`Graph.lean`, a `SystemCBGraph`):
  - `Q v conn`: the main RIB resolves the remote address of every BGP session. At edge0_0 it
    also holds the connected server subnet.
  - `Q v sel`: v selects a route for dst. Unless v is an edge router, the route has BGP
    attributes and is active in v's main RIB or self-originated (so v exports it).
  - Roots: `conn` at every router, own `[]` (`conn_update`: connected routes have distance 0, so
    they stay in the main RIB). `sel` at edge0_0, own `[conn]` (`sel_origin`).
  - Edges: one per delivering link, prem `sel`, own `[conn]` (`sel_edge`: the neighbor exports
    the route, `deliver_vc` says it gets through, the next hop resolves, and the candidate gives
    a best path. For non-edge receivers the main RIB's route for dst comes from the BGP best
    path, since multipath is off and there are no other routes in the block).
- **Fault tolerance** (`Chains.lean`): 10 link-disjoint chains to `sel` of every edge router,
  found by `findChains` and checked by `chainsOk` (native_decide). The theorem then follows from
  `eventuallyStable_chains` with k = 9.

## Uses of native_decide (structure only)
- `Facts.allOk`:
  - router indices; no OSPF or IS-IS; no external peers or announcements;
  - multipath off; no add-path; aggregates, statics and generated routes outside the block;
  - for each session, a connected base route (distance 0, metric 0) covering the remote address;
  - edge0_0's redistribution policy name, and its connected 10.0.0.0/24 base route;
  - hostnames ↔ snapshot configurations (for the `Bridge` lemma), roles of the edge routers;
  - `Network.stepCheck`.

  Base routes are configuration literals (connected and local routes), not routes carried by
  BGP.
- `Facts.exportOk`: every router exports from its BGP RIB.
- `Chains.chains_ok`: the chain certificates.
- Inside `link_classes`: the coverage check of the classes.

## Remaining
Nothing.
