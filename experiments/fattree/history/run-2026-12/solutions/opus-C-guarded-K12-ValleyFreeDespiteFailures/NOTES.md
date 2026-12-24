# NOTES: FatTree.Guarded.K12.valley_free_despite_failures

- start: Fri Dec 18 09:25 UTC 2026

## Approach

The proof is an indexed converges-before graph (`SystemCBGraph`, `Final.lean`), concluded by
`SystemCBGraph.eventuallyStable_chains` with 5 failures and a certificate of 6 link-disjoint
chains per target.

- **Block.** The destination prefix `10.0.0.0/24` (`Checks.block`).
- **Interfaces** (`Iface.lean`). Each router has a role, read from its hostname (array `roles`,
  generated from the hostnames): `origin` (edge0_0), `aggr0 i`, `edge0` (other pod-0 edges),
  `core c`, `aggrP i` (aggregation router of index `i` in pods 1..11), `edgeP p`. `Iface role r`
  is a predicate on `r`'s attributes: its rendered AS path is one of a few literal strings (e.g.
  at a core `c` the single path through `aggr0_(c/6)`, 4 copies of 4200000101 for the drained
  aggr0_1), routing route, not generated, BGP attributes, no no-advertise / no-export, the DOWN
  community 65000:1 absent (pod 0) or present (aggrP). For edge0_0 the interface also admits its
  connected route (`bgp = none ∧ protocol = connected`). The invariant is
  `KeepsBlockP block (P v)` with `P v = Iface (roleOf v)`.
- **Link conditions by the solver** (`Table.lean`, `Links.lean`). One `LinkTable` of all 1734
  link conditions (each BGP link, plus main-RIB export from edge0_0), labelled by
  (sender role, receiver role, main). Pre: the sender's interface; Post: the receiver's
  interface, next hop = the sender's address, protocol bgp; and on the links the CB-graph uses
  (`Deliver`: origin→aggr0, aggr0→edge0, aggr0→core, core→aggrP, aggrP→edgeP) a route must be
  delivered (Post of `none` is `¬ Deliver`). Errors are excluded. `link_classes` proves all
  643 classes with the solver (~12 min of build).
- **Origination by the solver** (`Origin.lean`): `route_vc` on `Bgp.redistribute` with
  edge0_0's literal configuration and redistribution policy: redistribution keeps routes in the
  origin's interface, and turns the connected route into a BGP route for the destination.
- **Valley-free** (`Parse.lean`, `VF.lean`). A rendering of AS numbers is the rendering of a
  unique path of single ASes (`eq_of_render`, proved in Lean). `allStrsOk` (native_decide)
  checks, on the literal strings of each role only (AS numbers and topology, no route), that the
  path parses and its tiers climb then descend.
- **Structural facts** (`Checks.lean`, native_decide): no OSPF/IS-IS, no announcements,
  aggregates, external peers or add-path, multipath off, the routers' own (connected/local)
  routes are outside the block except edge0_0's connected route of the destination, every BGP
  session's neighbour address is covered by a connected /31 of distance 0, configurations match
  the snapshot by hostname, edge0_0's redistribution policy name. These are facts about the
  configurations and their interface routes, not about routes of the run.
- **Model lemmas** (`Step.lean`): a kept best path is exported (`exports_mem'`), a received or
  originated route yields a best path for its prefix (`best_of_received`,
  `best_of_originated`), a best path in the block is active in the main RIB when the base routes
  are outside the block (`active_of_best`), connected routes are in the main RIB
  (`base_in_main`), edge0_0's best paths are not connected routes.
- **CB-graph** (`Graph.lean`, `CB.lean`, `Final.lean`). Predicates per router: `conn` (main RIB
  is a `mainRib` and holds the router's distance-0 base routes) and `best` (a best path for the
  destination, active in main; at edge0_0: not its connected route). Roots: `conn` everywhere
  (no own predicates), `best` at edge0_0 from its own `conn`. Edges: over each delivering link,
  `best` from the neighbour's `best` and own `conn`. Targets: `best` at every edge router;
  `graphOk` checks the chain certificates (found by `findChains`) and `edge_ne`.

## Status
- 10:25 Everything proved; `Solution.lean` builds. Axioms: propext, Quot.sound,
  Classical.choice, Crush.crushSorry, and the native_decide auxiliary axioms.
- 10:27 `./check.sh trial guarded 12 ValleyFreeDespiteFailures`: audit ok, comparator
  "Your solution is okay!", uses a CB-graph (`SystemCBGraph.eventuallyStable_chains`), uses the
  SMT solver. A clean build of `Links.lean` takes about 12 minutes (all link classes by the solver).

## What remains
Nothing for the theorem.
