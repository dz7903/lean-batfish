verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-open-K4-ValleyFree, 1327 lines).

- CB-graph: `Sol.G : SystemCBGraph network.system (Open network) Idx {}` (Solution.lean),
  concluded by `G.eventuallyStable` with targets `(v, best)` for every router; connectivity by
  `connected_chk` (`native_decide`). Roots `conn` (peers' addresses resolve in main; edge0_0
  has its connected dst route) everywhere and `best` at edge0_0 (own `conn`); CB-edges
  `best -> best` (own `conn`) over the 19 literal `cbEdges` (edge0_0 -> aggr0_*, aggr0_0 ->
  core0/1 and edge0_1, aggr0_1 -> core2/3, core0 -> aggr p_0, core2 -> aggr p_1, those -> their
  edge routers); `cbEdges_chk` checks each is a session. Obligations `conn_update`, `best_root`,
  `best_edge` (Graph.lean). No own induction toward stability (no `induction` in the folder).
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)`; `P`/`Bmk`/`iface` (Defs.lean) are
  hand-written per router: the AS path's rendering is one of a few literal strings (with
  aggr0_1's prepends), DOWN (65000:1) present or absent, no no-advertise/no-export, not
  generated, MED 0, received from self (edge0_0) or eBGP at distance 20, routing; edge0_0 also
  its connected route (`Plain0`). Not route lists.
- Symbolic converged predicates: `Qc`, `Qb` (Graph.lean:79/85) on tables and attributes.
- Solver: one `link_classes links_vc : table` (Links.lean, 85 entries) proves `keep` on every BGP
  link, the main-RIB export out of edge0_0, and `deliver` (a route of the receiver's interface,
  next hop the sender's address) on the 19 CB-edge links, used in `send_fits` (Inv.lean) and
  `best_edge` (Graph.lean:273). Edge0_0's origination by `route_vc` (Vcs.lean, keep + deliver).
  `triple_bgp_none`, `redistribute_bgp` carry no route. The WAN's dst announcements are rejected
  by `rejectsNet` (library check on configuration literals) and `import_none_of_rejects`.
- Valley-freeness (VF.lean): `AsPath.render_eq_ofList` (by hand, Lemmas.lean) makes a rendering
  of single ASNs determine the AS path; `iface_chk` (`native_decide`) checks that each interface
  literal parses back and its tiers are up-then-down: AS-number literals and the tier map, not a
  route a link carries.
- Other `native_decide` (Facts.lean, Graph.lean, Solution.lean): size, indices, hostnames/configs,
  `routerChk` (empty IGP/statics/aggregates/announcements in the block, multipath and add-path
  off, base routes outside the block except edge0_0's connected dst route, connected /31s of
  sessions, WAN `rejectsNet`), edge0_0's redistribution policy, `stepCheck`, CB-graph edges and
  connectivity.
