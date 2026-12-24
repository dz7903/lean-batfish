# Notes: FatTree.Guarded.K12.reach_despite_failures

Start: Fri Dec 18 05:11 UTC 2026

## Status

**Proved.** `./check.sh trial guarded 12 ReachDespiteFailures` passes: audit ok, comparator
accepts (axioms: propext, Quot.sound, Classical.choice, Crush.crushSorry, native_decide
auxiliaries), the theorem depends on `SystemCBGraph.eventuallyStable_chains`, and it uses the
SMT solver. A full rebuild of the trial folder takes about 20 s.

## Approach (files in this folder)

- `Defs.lean`: roles of routers for the destination 10.0.0.0/24 (`e00` = edge0_0, `aggr0`,
  `edge`, `core`, `aggrP`), and the **symbolic interfaces** `Iface`: predicates on attributes
  (DOWN community 65000:1, no-advertise/no-export, AS-path rendering as strings or the regex
  `reAggrP`, isBgpRoute, nonRouting, protocol, receivedFrom). `Recv`: what a router may receive
  (edge0_0 nothing). The link table: every BGP link (1728) with label (keep / deliver, sender role,
  receiver role), plus the 6 main-RIB export links of edge0_0. `delivers` marks the links of
  the valley-free paths: e00→aggr0, aggr0→edge, aggr0→core, core→aggrP, aggrP→edge.
- `Links.lean`: `link_classes` proves every link condition with the solver (24 classes):
  keep links keep routes within `Recv` of the receiver; deliver links deliver a route in the
  receiver's interface with next hop the sender's address.
- `Origin.lean`: `route_vc` proves edge0_0's redistribution stays in its interface and gives a
  BGP route (`origin_keep`), and that its connected route is originated (`origin_deliver`).
- `Graph.lean`: the CB-graph data. Invariant `Inv` = `KeepsBlockP blk (PI v)` ∧ `AllFwd`.
  Predicates `Q`: `conn` (neighbors' addresses resolve in the main RIB), `orig` (edge0_0's main
  RIB has a non-BGP route for the destination), `has` (a best path for the destination with BGP
  attributes, active in the main RIB or self-originated). Roots: `conn` at all routers, `orig`
  and `has` (own `[orig]`) at edge0_0. Edges: `has → has` along each delivering link, own
  `[conn]`. Structure checks `structChk` (decided by `native_decide`: topology, configured
  connected routes' prefixes/flags, no OSPF/IS-IS, sessions, edge0_0's BGP process literals)
  and `chainsChk` (6 link-disjoint chains per edge router, found by `findChains`).
- `Facts.lean`: the checks decided, and unpacked per router.
- `Lemmas.lean`: generic lemmas (`exports_mem'` for self-originated best paths,
  `localBest_net`, `cands_of_origin`, `mem_mainRib_sub`, `triple_conv`).
- `Proof.lean`: the CB-graph's verification conditions: `blockRouterP` (BlockRouterP from the
  link conditions via `sendFits`), `step_of` (update succeeds and keeps `Inv`), `root_conn`,
  `root_orig`, `root_has`, `edge_has` (uses `deliver`).
- `Solution.lean`: the `SystemCBGraph` `Trial.G` and the theorem, by
  `G.eventuallyStable_chains` with k = 5 (F ≤ 5 links; `bothWays` failures are covered by
  `sameLink`).

## Points for the hand review

- `native_decide` checks only structure: router/config correspondence (hostnames), topology,
  session flags, that configured base/static/generated routes are outside the destination
  (except edge0_0's connected 10.0.0.0/24, checked to be a connected non-BGP route) and that
  each BGP neighbor's /31 has a connected route, edge0_0's BGP process literals, and the chain
  certificates. No condition about the routes a link carries is decided by computation.

## Log
- 05:23 link VCs all proved by link_classes.
- 05:35 Origin, Graph, Facts, Lemmas compile.
- 05:44 Proof.lean and Solution.lean complete; build ok.
- 05:45 `./check.sh trial guarded 12 ReachDespiteFailures` passes.
