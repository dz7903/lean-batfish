verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K12-ValleyFree, 4505 lines).

- CB-graph: `Trial.graph : SystemCBGraph N.system (FatTree.Quiet N) Idx {}` (Graph.lean:671),
  generic in a network `N` meeting `Facts N`; concluded by `(graph hF).eventuallyStable` in
  `valley_free_of` (Graph.lean:752) with targets `(v, sel)` for every router, and
  `Solution.valley_free := valley_free_of Trial.facts`. Connectivity: `Facts.conn`, membership
  in the library's `closure` (8 rounds), turned into `connected_of_mem_closure`.
- The CB-graph is the argument: predicates `Q` (Graph.lean:381) `conn` (main RIB resolves
  every BGP neighbour address; edge0_0's main RIB holds its connected dst subnet) and `sel`
  (a BGP dst route in bgpBest, active in main or self-originated). Roots: `conn` at every
  router, `sel` at edge0_0 with own `[conn]` (`roots`, Graph.lean:91). Edges: `sel -> sel`
  with own `[conn]` over every session whose `labelOf` mode is `deliver` (`edges`,
  Graph.lean:96: e00->a0, a0->core, core->agg, a0->e0, agg->edge). `root_conn`, `root_sel`,
  `edge_sel` discharge them; `edge_sel` takes delivery from the solver's `Facts.vc`
  (Graph.lean:574), `root_sel` from `Facts.origin`.
- No induction of its own toward stability: the only inductions are the list fold of
  `localBest` (Update.lean:68) and the AS-path list in `asPath_of_render` (Render.lean:193,
  decoding a rendering). No time/router/distance induction; CB-graph theory not reproved.
- Symbolic interfaces: `Inv N v = KeepsBlockP block (Iface v)` (Graph.lean:273), kept by
  `step_blockP`. `Iface i = IfaceK (kindOf i) (pathsOf i)` (Iface.lean:65-130): hand-written
  attribute predicates per kind (up/down/edge/origin): generated = false, nonRouting = false,
  DOWN community absent going up / present going down, no NO_ADVERTISE/NO_EXPORT,
  `receivedFrom = self` at the origin, and the AS-path rendering in a literal list of strings
  per router (`paths`, ~2800 literal renderings written out from AS numbers, drained-aggr
  prepends and core groups); edge0_0 may also hold its connected subnet. Literal attribute
  values in the file, not lists of routes computed from the network.
- Symbolic converged predicates: `Q` is on the routers' tables (main, bgpBest) and route
  attributes, no route lists.
- Solver: every link condition by one `link_classes tableOk` (Links.lean:92, cvc5) over all
  sessions plus edge0_0's direct main-RIB exports: `deliver` (sender's interface arrives in
  receiver's interface with the sender's address as next hop), `block` (nothing passes) and
  `keep` (main-RIB export lands in the receiver's interface). Invariant preservation uses
  `Facts.vc`/`vcMain` (Graph.lean:299-304) on every link. edge0_0's origination by
  `route_vc_prepare` + `crush` (`origin_triple`, Origin.lean:46).
- Valley-freeness: `Facts.vf` / `allVf` (`native_decide`, Solution.lean:45) parses each
  literal rendering of `paths` into ASes, checks it re-renders to the same string and that the
  tiers (`tierOfAs` on the topology) go up then down; `asPath_of_render` (Render.lean, proved)
  transfers this to any route with that rendering. Strings of the hand-written interface and
  topology, not routes a link carries; structure, as in the K4 review.
- Other `native_decide` only on structure: `allRouterFacts` (index, no OSPF/IS-IS, statics/
  generated/aggregates/announcements/base routes outside the block except edge0_0's connected
  subnet, no external peers, export-from-BGP-RIB, no multipath/add-path, connected /31 per
  session with distance/metric 0, edge0_0's neighbours are aggr0, role/kind table agreement),
  `stepCheck`, `allConn` (CB-graph closure), `bgpE00`/`polE00` (redistribution policy name),
  `e00` index, hostname/uniqueness for the snapshot bridge. No finite route list in the
  invariant (audit ok).
