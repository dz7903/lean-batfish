verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-open-K20-ReachDespiteFailures, 1213 lines).

- CB-graph: `Sol.graph : SystemCBGraph` with index `Bool` (Graph.lean:824), concluded by
  `eventuallyStable_chains` with k = 9 (Graph.lean:924), targets `(v, true)` for all edge
  routers, certificates from `findChains` checked by `chainsOk` (`certs_ok`, `native_decide`,
  Graph.lean:902). Failures handled by the link-disjoint chains.
- Roots: `false` (`ConnQ`: session next hops and edge0_0's connected dst route in the main RIB)
  at every router (`conn_update`); `true` (`SelQ`) at edge0_0 with own `[false]` (`sel_root`).
  Edges `true -> true`, own `[false]`, over the delivery links (e00->aggr0, aggr0->core,
  core->aggr p, aggr->edge), discharged by `sel_edge` with the solver's `deliver_vc`
  (Graph.lean:851). The CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Graph.lean:560, `foldl_net`) is
  over a route list in a fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` (Graph.lean:345), `IfP k` hand-written per
  role on AS-path rendering (regexes `reOrig`, `reC`, `reAP`, literals), DOWN, no-advertise/
  no-export, `nonRouting`, BGP-ness, protocol/`receivedFrom` at edge0_0. No route lists.
  Converged predicates on tables and attributes.
- Solver: `link_classes keep_vc : keepTable` (LinksKeep.lean:12, 8010 entries, 32 classes) and
  `link_classes deliver_vc : deliverTable` (LinksDeliver.lean:12, 4000 links, 25 classes).
  edge0_0's redistribution by `route_vc_prepare` + `crush` (Origin.lean:21-32). WAN by
  `rejectsNet` + `import_none_of_rejects` (configuration check).
- `native_decide` only on structure: `allCheck` (Checks.lean:58: `stepCheck`, indices, no
  OSPF/IS-IS, block-free statics/generated/aggregates/announcements, no add-path, connected /31s
  per session, edge0_0 as only in-block base route, config literals, `rejectsNet`), `certs_ok`,
  `reOrig` parse. None checks routes a link carries.
