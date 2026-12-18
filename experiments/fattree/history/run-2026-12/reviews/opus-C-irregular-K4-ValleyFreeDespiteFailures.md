verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K4-ValleyFreeDespiteFailures, 1325 lines).

- CB-graph: `graph : SystemCBGraph network.system (Quiet network) Nat {}` (Graph.lean:41),
  concluded by `graph.eventuallyStable_chains` (Solution.lean:28) with k = 1, failed links
  `bothWays network F`, targets `(v, 0)` for the edge routers 12-19; two link-disjoint chains
  per target from the library's `findChains` (untrusted), checked by `chainsOk` under
  `native_decide` (`chains_ok`, Graph.lean:77). Distinct endpoints from `link_facts`.
- The CB-graph is the argument: predicates `Q v 0` (sends a best dst route, `Sends`), `Q v 1`
  (main resolves every BGP neighbour address), `Q 12 2` (edge0_0's connected dst route in main),
  CB.lean:30. Roots: `1` at every router, `2` and `0` (own `[2]`) at edge0_0 (Graph.lean:15).
  Edges: `0 -> 0` with own `[1]` over every BGP link with `wanted u v` (Links.lean: a hand-written
  up-from-edge0_0-to-cores-then-down relation on router indices). `conn_update`, `base_update`,
  `sel12_update`, `edge_update` (CB.lean:66-138) discharge them; `edge_update` takes delivery
  from the solver's kind-2 link classes.
- No induction of its own toward stability: the inductions (Moves.lean:109, 126) are over the
  list folded by `localBest`; VF.lean:39 is over a list in the AS-path decoding. No
  time/router/distance induction.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)`; `P`/`B`/`A`/`C` (Interfaces.lean) are
  hand-written attribute predicates per router: not generated, routing, no NO_ADVERTISE/
  NO_EXPORT, the DOWN community where it matters, `receivedFrom = self` at edge0_0, and the
  AS-path rendering equal to one of 1-4 literal strings per router (`strs`); edge0_0 may also
  hold its connected route. Literals, not route lists computed from the network. Converged
  predicates are on tables and attributes.
- Solver: every link condition by `link_classes linksOk` (Links.lean:91; per BGP link, kind 0
  BGP routes and kind 1 main-RIB routes keep the receiver's `P`, kind 2 delivers a `P v` route
  with the sender's address as next hop over the `wanted` links); edge0_0's redistribution by
  `route_vc` (Origin.lean:30, 45).
- Valley-freeness: `strs_ok`/`empty_ok` (`native_decide`, VF.lean:180-183) decode each literal
  string of `strs` into ASes and check the tier sequence up-then-down with the topology;
  `decode` (proved) transfers it to any route with that rendering. Checks strings of the
  hand-written interface, not routes a link carries; acceptable as structure.
- Other `native_decide` only on structure (Basics.lean, CB.lean:102, Graph.lean:78-82): size,
  indices, `stepCheck`, hostnames, no OSPF/IS-IS/external peers/add-path, statics/generated/
  announcements/aggregates outside the block, BGP process settings, export-from-BGP-RIB,
  connected /31 per neighbour and edge0_0's connected dst route, redistribution policy present,
  chains, edge-router indices. No finite route list (audit ok).
