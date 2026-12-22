verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K12-Reach, 1099 lines).

- CB-graph: `Sol.G : SystemCBGraph network.system (Quiet network) Pr {}` (Graph.lean:610),
  concluded by `(G hvc).eventuallyStable` (Graph.lean:651) with targets `(v, sel)` for every
  router; connectivity from `closure roots edges 10` by `native_decide` (`chk_conn`,
  Graph.lean:643). Reach is read off `sel` directly. check.log confirms the dependency on
  `SystemCBGraph.eventuallyStable`.
- The CB-graph is the argument: predicates `conn` (main RIB resolves every BGP neighbour's
  address), `orig` (edge0_0's main RIB holds its connected dst route), `sel` (a BGP dst route in
  bgpBest), Graph.lean:49. Roots (Graph.lean:579): `conn` at every router (`conn_update`),
  `orig` at edge0_0, `sel` at edge0_0 with own `orig` (`sel_e00`, origination). Edges
  (Graph.lean:583): `sel -> sel` with own `conn` over every session whose tiers are in
  `delivers` (e00->a0, a0->core, a0->edge, core->ap, ap->edge); `sel_edge` (Graph.lean:525)
  does the per-edge work from the solver's delivery VC (`link_triple` with `deliver`).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:61,
  `foldl_keeps_network`) is over a list in a fold. No recursive theorems; CB theory not reproved.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` (Graph.lean:40), `P = PT (tierOf v)`
  (Defs.lean:51), hand-written per tier on attributes (generated flag, BGP attributes, AS-path
  rendering `""` / `"4200000200"` / finite regexes `reCore`, `reAp`, communities 65000:1,
  NO_ADVERTISE, NO_EXPORT). `tierOf` classifies by hostname; no route lists. Converged
  predicates `Q` are stated on tables and attributes.
- Solver: every link condition by `link_classes`: `tableE_vc` (LinksE.lean, edge0_0's BGP
  sessions and main-RIB exports, default solver mode, ids not abstracted) and `tableR_vc`
  (Links.lean, the other 1688 links, library option `smt.classes.checked`: regex inclusions by
  `regular` in the kernel, the rest by crush, as accepted in opus-C-plain-K12-Reach); both keep
  the interface and, on `delivers` links, deliver a route with the sender as next hop.
  Origination at edge0_0 by `route_vc_prepare` + `crush` (`redist_fits`, `redist_some`,
  Origin.lean). One trivial branch (a route with no BGP attributes over the BGP transfer) uses
  the library's `triple_bgp_none` (Graph.lean:294), as in the earlier reviews; its main-RIB
  export is solver-proved (`main_triple`).
- `native_decide` only on structure (Graph.lean:84-132, 643; Origin.lean `decide` on the dst
  literal): `stepCheck`, indices, absence of OSPF/IS-IS/external peers/announcements, statics,
  generated routes, aggregates and local IGP routes outside the destination, the configured
  connected routes (no BGP attributes, only edge0_0's in the block, neighbour addresses covered
  at distance 0), session flags (no add-path, advertise-inactive), hostnames/configs, tiers,
  edge0_0's process and redistribution policy name, CB connectivity. None checks what a link
  carries. No finite route list in the invariant (audit ok).
