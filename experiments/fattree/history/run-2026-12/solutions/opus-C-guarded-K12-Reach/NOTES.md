# Notes: FatTree.Guarded.K12.reach

date: Fri Dec 18 04:00:26 UTC 2026 (start)

## Status

**Proved.** `./check.sh trial guarded 12 Reach` passes: comparator accepts, the theorem goes
through `SystemCBGraph.eventuallyStable`, and its axioms include `Crush.crushSorry`.
Full check takes about 30 s (link classes about 7 s).

date: Fri Dec 18 04:28:16 UTC 2026 (solution builds and passes check.sh)

## Approach

The proof is a CB-graph (`SystemCBGraph`, index type `Bool`), with a symbolic invariant
(`KeepsBlockP`), and the SMT solver handles every condition on routes.

### Modules
- `Table.lean`: roles (`e00` = edge0_0, `e` = other edges, `a0` = pod-0 aggregation routers,
  `a` = other aggregation routers, `c` = cores), the interfaces `iface` (predicates on the AS-path
  rendering with regexes, membership of the communities 65000:1 / no-advertise / no-export,
  `nonRouting`, `isBgpRoute`, `receivedFrom`), and the `LinkTable` of all 2598 link conditions:
  `keep` (transfer stays in the receiver's interface, as a BGP route), `keepMain` (the same for
  edge0_0's main-RIB routes, `transferMain`), and `deliver` (on the CB-edges' links the transfer
  gives a route whose next hop is the sender's address).
- `Links.lean`: `link_classes` proves all of them (41 classes) with the solver.
- `Origin.lean`: edge0_0's redistribution, by `route_vc`: it keeps the interface, and it
  originates the destination from its connected route.
- `Proof.lean`: configuration and topology checks (`structOk`, one `native_decide`), the
  configuration bridge (`cfg`), each router's `BlockRouterP`, and `step_keeps` (every update keeps
  the invariant, via `step_blockP`).
- `Lemmas.lean`: generic facts about one update (export of an originated best path, a
  redistributed route is a candidate, `localBest` keeps a route per prefix, main-RIB membership).
- `CB.lean`: the converged predicates and their verification conditions:
  - `Q v false` (*conn*): BGP neighbours' addresses resolve in v's main RIB and the main RIB
    holds v's best base routes. CB-root for every router (`conn_root`).
  - `Q v true` (*sel*): v has a best path for the destination that is a BGP route and that it
    advertises (active in the main RIB or originated by v). CB-root at edge0_0 with own [conn]
    (`sel_root`), CB-edges over the links edge0_0→aggr0_*, aggr0_*→core*, core*→aggr(p≠0),
    aggr(p≠0)→edge(p), aggr0_*→edge0_x (`sel_edge`, own [conn]).
- `Solution.lean`: the roots and edges, connectivity of every router's *sel* by
  `native_decide` on `closure roots edges 8`, and `G.eventuallyStable`.

### Uses of `native_decide` (no routes propagated)
- `structOk`: router indices / hostnames, no OSPF/IS-IS/statics/generated/aggregates/external
  peers, no add-path, no multipath, every router exports from its BGP RIB, every BGP session's
  next hop is covered by a connected base route of the router (the interfaces' connected
  routes), edge0_0's base routes carry no BGP attributes and include its connected
  10.0.0.0/24, edge0_0's redistribution policy names, and which index is edge0_0. The base-route
  checks read connected/local routes derived from the interface configuration (configuration
  literals), never a propagated route.
- `pol00_isSome` (edge0_0's policy exists), `Network.stepCheck` (library check that updates do
  not fail), `targets_closed` (CB-graph connectivity).

## What remains
Nothing for this theorem.
