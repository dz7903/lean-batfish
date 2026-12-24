# Notes: FatTree.Open.K4.reach

Started: Thu Dec 10 02:13:54 UTC 2026. Finished: Thu Dec 10 03:06:04 UTC 2026. **Status: proved**;
`./check.sh trial open 4 Reach` passes (comparator, CB-graph, solver).

## Approach
- **Block**: the prefix `dst` (10.0.0.0/24). **Invariant**: `KeepsBlockP blk (Iface (role v))`.
- **Roles**: edge0_0 (0), aggr0_x (1), cores (2), other aggregation routers (3), other edges (4).
  `IfaceBgp k` (`Defs.lean`) is a predicate on a route's attributes: the AS path's rendering
  (literal strings for roles 0-2, regexes `reAggr`/`reEdge` for 3-4), membership of 65000:1,
  NO_EXPORT and NO_ADVERTISE, `nonRouting`, `generated`. `Iface 0` also admits edge0_0's
  connected route (no BGP attributes).
- **Link VCs, by the solver** (`Links.lean`, `link_classes`):
  `keepVc` (every BGP link keeps the receiver's interface), `mainVc` (edge0_0's direct
  main-RIB export), `deliverVc` (on the CB-graph's links a route of the sender's interface
  gets through, with the sender's address as next hop).
- **Origination at edge0_0** (`Orig.lean`): `route_vc` on `Bgp.redistribute` with the
  configuration as a literal; the BGP process enters through its router id / eBGP distance as
  hypotheses (letting `reduceClosed` evaluate `proc12.ebgpAdminCost` made the kernel reject).
- **WAN**: the cores' imports reject 10.0.0.0/24 whatever the attributes (`rejectsNet`,
  checked on the configuration by native_decide), so `Open` inputs never reach the block.
- **CB-graph** (`Graph.lean`, `SystemCBGraph` in `Solution.lean`), predicates indexed by Bool:
  `conn` (main RIB resolves all BGP neighbors' addresses; at edge0_0 also holds its connected
  dst route) is a root at every router (`Conn.lean`); `sel` (a selected route for dst with
  the router's `IfaceBgp`) is a root at edge0_0 (`Root.lean`, own = [conn]) and edges
  role 0->1, 1->2, 2->3, 1->4, 3->4 over every BGP link (`Edge.lean`, own = [conn]).
  Connectivity of every `sel` by `native_decide` (`connected`). Conclusion from
  `SystemCBGraph.eventuallyStable`; FromOrigin from the interfaces (`Origin.lean`, crush).
- **Invariant step** (`Inv.lean`): `step_blockP` with `BlockRouterP` per router.

## native_decide facts (`Facts.lean`, `Conn.lean`, `Graph.lean`)
Indices, sizes, session flags (add-path, advertise-inactive), hostnames/configs, emptiness of
OSPF/IS-IS, `stepCheck`, `rejectsNet` on the WAN sessions, CB-graph connectivity, and facts
about the routes the configurations themselves give (base = connected/local routes): which are
in the block (only edge0_0's connected 10.0.0.0/24, with no BGP attributes), and that each BGP
neighbor's /31 has a connected route of admin 0 (`conn_base`, `conn_dst`). No fact about a
route carried by BGP is decided by computation.

## Pitfalls met
- Interfaces must exclude NO_EXPORT/NO_ADVERTISE or the delivery VCs are false.
- A wrong regex (one digit short) shows up as a solver timeout, not a counterexample.
- `crush` on `reAggr.find s -> reEdge.find s` looped in whnf; avoided by putting the
  `reEdge` fact into role 3's interface.

## Log
- 02:13 start. 02:36 keep VCs proved. 02:52 CB-graph skeleton + fromOrigin.
- ~02:58 inv_update, delivery VCs, sel_edge, conn_update. ~03:04 orig VCs, sel_root.
- 03:05 `./check.sh trial open 4 Reach` passes.
