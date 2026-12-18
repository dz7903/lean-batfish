verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K4-ValleyFree, 1199 lines).

- CB-graph: `Trial.cbGraph : SystemCBGraph N.system (Quiet N) Idx {}` (Assemble.lean:44),
  concluded by `cbGraph.eventuallyStable` (Assemble.lean:128) with targets `(v, best)` for
  every router; connectivity by `connected` under `native_decide` (Assemble.lean:71).
- The CB-graph is the argument: predicates `conn` (main RIB resolves every BGP neighbour
  address), `orig` (edge0_0's connected dst route in main) and `best` (a dst route of
  `IfaceB v` in bgpBest, active in main except at edge0_0), Graph.lean:29. Roots: `conn` at
  every router, `orig` at edge0_0, `best` at edge0_0 with own `[orig]` (Assemble.lean:23).
  Edges: `best -> best` with own `[conn]` over the 19 sessions of `tree` (Tables.lean:23), a
  spanning tree from edge0_0 over all 20 routers avoiding the absent core1-aggr1_0 link, each
  checked to be a session (`tree_links`, Facts.lean:94). `root_conn`, `root_orig`,
  `root_best`, `edge_best` (Graph.lean:86-144); `edge_best` takes delivery from the solver's
  `liveOk`.
- No induction of its own toward stability: the only recursion in a theorem is
  `foldl_has` (LiveLemmas.lean:61), structural over the list folded by `localBest`; the
  string decoding lemmas (Decode.lean) are about renderings. No time/router/distance
  induction.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Iface v)` (Keep.lean:138). `Iface`/`IfaceB`/
  `Body` (Interfaces.lean:45-104) are hand-written attribute predicates per router: BGP, not
  generated, routing (except edge0_0), no NO_ADVERTISE/NO_EXPORT, the DOWN community where it
  matters, `receivedFrom = self` at edge0_0, and the AS-path rendering equal to one of 1-4
  literal strings per router (the paths the policies allow, incl. aggr0_1's triple and
  aggr2_0's double prepends); edge0_0 may also hold its non-BGP connected route. Literal
  attribute values, not lists of routes computed from the network. Converged predicates are
  on tables and `IfaceB`.
- Solver: every link condition by `link_classes`: `keepOk` (Tables.lean:44; all 64 sessions
  plus edge0_0's main-RIB exports, sender's `IfaceB` into receiver's `IfaceB`) and `liveOk`
  (Tables.lean:59; the 19 `tree` sessions deliver a route with the sender's address as next
  hop). edge0_0's redistribution by `route_vc` / `route_vc_prepare` + `crush`
  (`redist_keeps`, `redist_live`, Tables.lean:83-109).
- Valley-freeness: `lits` (Assemble.lean:76) restates the literals of `Body`, tied to it by
  `body_lits` (simp, not computation); `lits_vf` (`native_decide`, Assemble.lean:100) decodes
  each literal string into ASes and checks the tier sequence up-then-down using the topology,
  and `path_eq_of_render` (Decode.lean, proved) transfers it to any route with that rendering.
  This checks strings of the hand-written interface and the topology, not routes a link
  carries; acceptable as structure (like regex parsing).
- Other `native_decide` only on structure (Facts.lean:26-106, Assemble.lean:33): size,
  indices, `stepCheck`, static/generated/OSPF/IS-IS/announcement/aggregate/base prefixes
  outside the block except edge0_0's connected dst route, no OSPF/IS-IS/external peers,
  export-from-BGP-RIB, no multipath/add-path, connected /31 per session, edge0_0's
  redistribution policy name, `tree` sessions, hostnames, edge distinctness. No finite route
  list (audit ok).
