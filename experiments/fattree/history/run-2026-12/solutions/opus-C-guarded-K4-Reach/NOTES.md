# NOTES — FatTree.Guarded.K4.reach

**Status: proved.** `./check.sh trial guarded 4 Reach` passes: the audit, comparator (same
statement, kernel accepts), `uses-cbgraph.sh` (through `SystemCBGraph.eventuallyStable`) and
`uses-solver.sh` (axioms include `Crush.crushSorry`).

## Approach

A `SystemCBGraph` of `network.system` (`Graph.lean`, `G`), concluded with
`SystemCBGraph.eventuallyStable`.

**Invariant** (`Invariant.lean`): `KeepsBlockP blk (I (roleOf v))` with `blk` = the
destination 10.0.0.0/24. The interfaces (`Defs.lean`) are predicates on a route's attributes,
by role:

| role | routers | interface of a route for the destination |
| --- | --- | --- |
| `e00` | edge0_0 (12) | no BGP attributes (its connected route), or originated by itself (`receivedFrom = self`), empty AS path, no `65000:1`, no no-advertise/no-export |
| `a0` | aggr0_0, aggr0_1 | AS path renders `4200000200`, no `65000:1` |
| `coreL`/`coreR` | core0,1 / core2,3 | AS path renders `4200000100 4200000200` / `4200000101 ×4 4200000200` (drained aggr0_1) |
| `apL`/`apR` | aggr p_0 / aggr p_1, p ≠ 0 | AS path renders one of the two core paths above (one per core), `65000:1` present |
| `edge` | other edge routers | any BGP route |

(all non-`e00` ones: BGP attributes, not generated, not non-routing, sendable.)
An update keeps it by `step_blockP`; `BlockRouterP`'s link conditions (`send`) come from the
link table's `keep`/`keepMain` conditions, the origination condition from `redist_keep`.

**Link conditions by the solver** (`Links.lean`): one `LinkTable` (`Defs.lean`, `table`) with
labels `keep u v` (transfer keeps routes in the receiver's BGP interface), `keepMain u v`
(the same for main-RIB exports of edge0_0) and `deliver u v` (transfer delivers a route of the
receiver's interface with next hop the sender's address, no error) for every link along which
the destination's route travels. `link_classes` proves all 98 link conditions (36 classes) with
the solver. The redistribution of edge0_0's network statement is `route_vc` (`Origin.lean`).

**Converged predicates** (`Graph.lean`), `Idx = conn | sel`:
* `conn v`: the main RIB resolves every BGP neighbor's address (and edge0_0's holds its
  connected route for the destination). CB-root of every router (connected routes have
  distance 0, learned routes distance ≥ 1: `min_base`).
* `sel v` (`Sel`): the router selects (`bgpBest`) a BGP route for the destination that it
  sends on (self-originated, or active in its main RIB). CB-root at edge0_0 (own `conn`),
  CB-edges u → v (own `conn`) for every link with `delivers (role u) (role v)`:
  e00→a0, a0→core, a0→edge0_1, coreL→apL, coreR→apR, ap→edge.
* Targets: `sel` of all 20 routers, connected by `native_decide` (`targets_connected`).

## What `native_decide` checks (`Facts.lean`, `Graph.lean`)

Structure only: router count and indices, no OSPF/IS-IS/statics/generated/aggregates/
announcements/external peers, sessions' add-path and distances, `exportBgpFromBgpRib`,
multipath off, the redistribution policy name list and hostname uniqueness of edge0_0's
config, the CB-graph's connectivity; and the interface (connected/local) routes of the
configurations (`base`): that each neighbor's /31 has a connected route of distance 0, that
they are forwarding, and that only edge0_0 has one for the destination (a connected route).
No route carried by BGP is evaluated.

## Files

`Defs.lean` (roles, interfaces, table), `Links.lean` (`link_classes`), `Facts.lean`,
`Origin.lean` (`route_vc`), `Lemmas.lean` (exports, `localBest`, step structure),
`Invariant.lean`, `Graph.lean`, `Solution.lean`.

## Log

- date: Wed Dec  9 22:14 UTC 2026 — started; reading the library.
- date: Wed Dec  9 22:27 UTC 2026 — interfaces and link table; `link_classes` proves all link
  conditions after switching the interfaces from regexes to exact renderings per role (the
  regex versions timed out in the solver).
- date: Wed Dec  9 22:35 UTC 2026 — invariant preserved (`Invariant.lean`).
- date: Wed Dec  9 22:40 UTC 2026 — CB-graph, roots and edges done; `Solution.lean` builds and
  `./check.sh trial guarded 4 Reach` passes.
