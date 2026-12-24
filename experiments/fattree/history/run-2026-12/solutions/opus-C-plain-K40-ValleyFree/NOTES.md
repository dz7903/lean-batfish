# NOTES — FatTree.Plain.K40.valley_free

Started: Wed Dec 23 00:30 UTC 2026

## Status

**Proved.** `./check.sh trial plain 40 ValleyFree` passes (audit ok, comparator ok, CB-graph
`SystemCBGraph.eventuallyStable` found, axioms `propext, Classical.choice, Quot.sound,
Crush.crushSorry` plus native_decide's). Full build ≈ 1.5–2 min.

## Approach

Block = the destination prefix 10.0.0.0/24 (`block`). Routers fall in six kinds by hostname
(`Defs.lean: kindOf`): e0 (`edge0_0`), ex (other edges of pod 0), a0 (aggregation of pod 0),
c (cores), ap (aggregation of pods ≠ 0), ep (edges of pods ≠ 0).

**Symbolic interfaces** (`Defs.lean`), predicates on a route's attributes:
- `Base`: protocol bgp, not non-routing, not generated, weight 0, local-pref 100, learned,
  no NO_ADVERTISE/NO_EXPORT; for non-origin kinds also "the AS path contains 4200000200"
  (`containsAs`, needed so that `edge0_0` rejects what it hears back).
- `Short k`: the shortest shape, a regex on the AS-path rendering plus its length `d`
  (a0: `^4200000200$`, 1; ex/c: `^A0 E0$`, 2; ap: `^C A0 E0$`, 3; ep: `^A' C A0 E0$`, 4).
- `Intf k` (the interface, used through `KeepsBlockP`): `Short k`, or length ≥ d+2.
- e0: `OriginRoute` (no BGP attrs, or empty path, no special communities, received from self).

**Link VCs by the solver** (`K40Links.lean`, `link_classes`, 17 classes for 66 039 link
entries): one table with (a) every link: `Intf sender → Intf receiver ∧ receivedFrom = sender`
(and the main-RIB export of `edge0_0`), (b) one "parent" link per router:
`Short parent → ∃ delivered route, Short child, from the parent, next hop = parent address,
network = dst` (errors excluded).
Other solver proofs: `Dominance.lean` (`dominates_vc`: a shortest route beats any other of the
interface), `K40Origin.lean` (`route_vc` on `edge0_0`'s redistribution policy: it makes a route
of the origin's interface, and makes one from the connected route), `Valley.lean`
(`crush`: splitting a rendering in the shapes into the strings of its ASes; no bracket).

**Invariant** (`Inv.lean: inv_update`): `step_blockP` with `BlockRouterP` built from
Boolean structure checks (`routerCheck`, native_decide) and the link VCs.

**CB-graph** (`Graph.lean: graph`, a `SystemCBGraph`), indices `Idx.conn | Idx.route`:
- `conn` (`ConnQ`): main RIB is a `mainRib`, has a route covering each BGP neighbor's
  address, and (origin) its connected route for dst. CB-root at every router (`conn_update`).
- `route` (`RouteQ`): bgpBest has a route for dst that is sent on (active or own), and every
  route for dst in bgpBest and main RIB is `Short`. CB-root at `edge0_0` with own `conn`
  (`Root.lean: root_update`); CB-edges parent→child with own `conn` (`Edge.lean: edge_update`:
  candidates fit `Intf ∧ (from parent → Short)`, the parent's shortest route arrives and
  resolves, `selectBgp_dominant_of` + dominance gives only shortest selected, main RIB keeps one).
- Connectivity of every `(v, route)` (`route_connected`): a proof of `Connected` along the
  parent links (structural, by the kind's depth); it only shows the graph is connected; the
  stability conclusion is `SystemCBGraph.eventuallyStable`.

**Final** (`Graph.lean: eventuallyStable_edgeValleyFree`): every router selects (from
`RouteQ`); an edge router's selected route is `Short` (e0/ex/ep), hence valley-free
(`Valley.lean`): segments are single ASes (solver: no bracket), length gives the number of
segments, the solver splits the rendering, each AS string's regex language is a finite set of
numbers (`Cre.incl`, native_decide on regexes) whose tiers are checked by native_decide
(`tierOfAs`, topology).

## native_decide uses (no route flowing through BGP)
`netCheck` (library `stepCheck`, no OSPF/IS-IS, statics/generated/aggregates/announcements
outside the block, sessions without add-path, distinct neighbor addresses, the connected routes
the configuration defines for interfaces cover the neighbors' addresses; at `edge0_0`, its
connected/local routes in the block have no BGP attributes), `e0Check` (edge0_0 has its
connected route for 10.0.0.0/24), `parentCheck` (topology), `TierFacts` (tiers of AS
numbers), regex-language inclusions, config literals of `edge0_0` (hostname/bridge, policy
names), and `link_classes`' coverage check.

## Log
- 00:47 k4 link classes all proved by solver.
- 01:02 invariant, conn root, CB-edge, dominance proved generically.
- 01:21 first complete proof; check.sh passes.
- 01:26 converged predicate `ConnQ` restated on main-RIB attributes (no list of base routes);
  check.sh passes again.
