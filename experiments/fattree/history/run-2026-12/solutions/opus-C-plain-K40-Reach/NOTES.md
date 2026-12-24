# NOTES — `FatTree.Plain.K40.reach` (40 pods, policy `plain`)

Started: Tue Dec 22 17:44 UTC 2026

## Approach

A `SystemCBGraph` of the network (`Graph.lean`, `graph`), conclusion by
`SystemCBGraph.eventuallyStable` (`reach_of`). Symbolic interfaces and converged predicates;
every link condition by the SMT solver through `link_classes`.

- **Classes** (`Common.lean`): routers by distance from `edge0_0`: 0 `edge0_0`, 1 `aggr0_i`,
  2 cores, 3 `edge0_x` (x ≠ 0), 4 `aggr<p>_i` (p ≠ 0), 5 `edge<p>_x` (p ≠ 0); distances
  0,1,2,2,3,4.
- **Interfaces** `Iface c` (predicates on attributes, used through `KeepsBlockP` with the block
  `{dst}`): at `edge0_0` its connected route or the route it originates (`Conn ∨ Orig`);
  elsewhere `Learned c`: eBGP route, admin 20, metric 0, weight 0, local preference 100,
  learned, no no-advertise/no-export, path has the origin's AS (`HasOrigin`), length ≥ the
  distance, and of the shortest-path shape (regex on the rendering) when its length equals the
  distance. `Good c`: `Learned c` and length = distance (at `edge0_0`: `Orig`).
- **Converged predicates** (`Q v false/true`): `QConn` (main RIB resolves the neighbors'
  addresses; at `edge0_0` holds its connected route), `QRoute` (selects a route for `dst`;
  `edge0_0` its own `Orig` route; others only `Good` routes in `bgpBest` and the main RIB, one of
  them active).
- **CB-roots**: `(v,false)` for every router (`conn_root`); `(edge0_0,true)` with own `[false]`
  (`orig_root`: redistribution of the connected route, `localBest`/`evictSameSource` keep it).
- **CB-edges**: `(u,true) → (v,true)` with own `[false]` over the first link from a neighbor one
  step closer (`route_edge`): the parent's `Good` route is exported (kept as active, or as the
  origin's own route under `exportBgpFromBgpRib`), delivered `Good` (solver), a candidate from the
  same source exists (`bgpCandidates_mem`), candidates from that source are `Good`, others in
  the interface (`bgpCandidates_fits` with per-sender predicates), and `Dominates (Learned c)
  (Good c)` (solver) makes the selection `Good`; `step_main_blockP` puts it in the main RIB.
- **Invariant** `KeepsBlockP blk (Iface (cls v))`, kept by `step_blockP` with `BlockRouterP`
  whose `send` fields come from the solver's link table.

## Solver VCs (`Tables.lean`, `VcK40.lean`)
- `invTable`: every link (and, for `edge0_0`, its main-RIB export of the connected route):
  route in sender's interface ⇒ result in receiver's interface, learned from the sender
  (nothing into `edge0_0`; `Good` when from `edge0_0`). `link_classes`, ~30 s for 40 pods.
- `delTable`: links from a router one step closer: `Good` ⇒ delivers a `Good` route, next hop
  and received-from = the sender's address.
- `dom1..dom5` (`dominates_vc`), `redist_vc` (`route_vc` on `edge0_0`'s literal config).

## Computed checks (native_decide)
`stepCheck`, `routersCheck` (topology, configuration literals: no OSPF/IS-IS, no
announcements/aggregates/external peers/add-path, BGP processes without multipath,
`exportBgpFromBgpRib`, the routers' own base (connected/local) routes outside the block except
`edge0_0`'s connected route, base connected routes covering the link addresses, distinct
neighbor addresses), `cls_zero`, config bridge (`uniqueHost`, hostname), and the CB-graph's
connectivity (`connectedCheck`: library `closure`, 6 rounds).

## Lessons
- Facts `containsAs p 4200000200` in a link's context make z3 time out (word equations from
  `add_path_facts`): hidden behind `HasOrigin` + simp lemmas passed to `link_classes`.
- First AS of distance-4 shapes is `[0-9]+` (z3 times out on the exact pattern).
- Never write `network.routers[i]` with a concrete index/`Fin` in a statement: the bound's
  elaboration whnf's the network. Use `cfgOf network u`, `network.routers[u]?`, generic lemmas.
- Interpreted code: hoist `closure` out of the `all` lambda (`allIn`), else recomputed per target.

## Milestones
- 18:05 all link classes proved on k4.
- 18:13 link classes for 40 pods proved (`VcK40`, ~30 s).
- 18:40 generic proof `Graph.lean` compiles (invariant, roots, edge, assembly).
- 19:15 `Solution.lean` builds (~35 s on top of the libraries).
- 19:17 `./check.sh trial plain 40 Reach` passes: audit ok, comparator accepts, the theorem
  depends on `SystemCBGraph.eventuallyStable` and on `Crush.crushSorry`.

## Status

Proved: `FatTree.Plain.K40.reach`, no `sorry`. Nothing remains.

A point for the reader: `routersCheck` (native_decide) reads the routers' *base* routes,
which are configuration literals (connected and local routes of the interfaces): it checks that
they are outside the block except `edge0_0`'s connected route (which the check reads as
`Conn`), and that each link address is covered by a connected route of distance 0. No BGP route
or link transfer is decided by computation; those go to the solver.
