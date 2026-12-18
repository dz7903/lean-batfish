verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K4-ValleyFree, 1230 lines).

- CB-graph: `VF.graph : SystemCBGraph network.system (Quiet network) Bool {}` (Solution.lean),
  concluded by `VF.graph.eventuallyStable` with targets `(v, true)` for every router;
  connectivity by `connected_ok` (`native_decide`, Graph.lean:44). Roots `false` (peers'
  addresses resolve; edge0_0 has its connected dst route) everywhere and `true` at edge0_0
  (own `false`); CB-edges `true -> true` (own `false`) over the 19 literal `deliverPairs`
  (edge0_0 -> aggr0_*, aggr0_0 -> core0/1 and edge0_1, aggr0_1 -> core2/3, cores -> pods 1-3
  aggregation, those -> their edge routers); `edges_ok` checks by `native_decide` that each is
  a session. Obligations `root_conn`, `root_sel12`, `edge_sel`. No own induction toward
  stability (Select.lean:98 is a list induction for `localBest_nonempty`).
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)`; `P`/`P₀` (Iface.lean) are hand-written
  per router: the AS path's rendering is one of a few literal strings (the valley-free paths,
  with aggr0_1's prepends), DOWN absent going up / present going down, no-advertise/no-export,
  generated, nonRouting, receivedFrom = self at edge0_0. Not route lists.
- Symbolic converged predicates: `Q` (Graph.lean:23) on tables and attributes.
- Solver: one `link_classes links_vc : table` (Links.lean) proves `keep` on all 64 BGP links,
  `keepMain` on edge0_0's 2 main-RIB exports and `deliver` (a route with the sender's address
  as next hop, no error) on the 19 deliver pairs, used in `send` and `edge_sel`
  (Graph.lean:226). Edge0_0's origination by `route_vc_prepare` + `crush` (`origin_keep`,
  `origin_deliver`). `triple_bgp_none` and `redistribute_bgp` carry no route (as before).
- Valley-freeness (Decode.lean): `render_words` proves (by hand) that a rendering of single
  ASNs determines the AS path; `strs_ok` (`native_decide`) checks that each hand-written
  rendering literal of the interfaces parses back and that its ASNs' tiers are up-then-down.
  This evaluates only AS-number literals and the topology's tier map, not a route a link
  carries, so it is within "configuration literals / regular-expression parsing".
- Other `native_decide` (Facts.lean, Graph.lean): size, indices, `stepCheck`, senders,
  hostnames/configs, `plainB` (empty IGP/statics/aggregates, multipath off), connected /31s of
  sessions, base routes in the block, edge0_0's connected dst route and BGP process, the
  redistribution policy's presence, CB-graph edges and connectivity.
