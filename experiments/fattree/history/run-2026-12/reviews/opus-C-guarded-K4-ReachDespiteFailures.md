verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K4-ReachDespiteFailures, 1077 lines).

- CB-graph: `graph : SystemCBGraph network.system (Quiet network) Idx {}` (Graph.lean),
  concluded by `graph.eventuallyStable_chains` with k = 1, F₀ = F (Solution.lean); targets
  `(v, best)` for every edge router; two link-disjoint chains each (`findChains`, checked by
  `chainsOk ... 1` with `native_decide`, `cert_ok`). Roots `conn` everywhere and `best` at
  edge0_0 (own `conn`); CB-edges `best -> best` (own `conn`) over every session whose roles
  are `deliverable` (e0->a0, a0->core, a0->e, core->a, a->e; Defs.lean). Obligations
  `conn_update`, `root_vc`, `edge_vc`. No own induction toward stability (Root.lean:69 is a
  list induction for `localBest_net`).
- Symbolic interfaces: `Inv v = KeepsBlockP block (Iface (roleOf v))` (Inv.lean:20); `Iface`
  is hand-written per role on attributes: AS-path rendering (`""`, `"4200000200"`, regexes
  `reCore`, `reA` that include drained aggr0_1's prepends), DOWN present/absent,
  no-advertise/no-export, generated, nonRouting, receivedFrom = self at edge0_0. `roleOf` is a
  literal index table. No route lists.
- Symbolic converged predicates: `Q conn` (peers' addresses resolve; edge0_0's main has a
  connected dst route) and `Q best` (a BGP dst route in bgpBest, active or self-originated),
  on tables and attributes (Steps.lean:77). NOTES says `conn` was restated from a route list to
  this form before finishing; the final version has no list.
- Solver: one `link_classes links_ok : table` (Links.lean, 160 classes) proves `keep` on every
  BGP link, `keepMain` for main-RIB exports, and `deliver` (a dst route with the sender's
  address as next hop, no error) on the deliverable links, used by `keep_vc`, `keepMain_vc`,
  `deliver_vc` (Inv.lean:134-150) and `edge_vc`. Edge0_0's redistribution by `route_vc_prepare`
  + `crush` (`redist_keep`, `redist_deliver`). Library lemmas `triple_bgp_none` (no BGP
  attributes: the BGP export sends nothing) and `redistribute_bgp` (redistributing a BGP route
  gives nothing) carry no route, as in earlier compliant reviews.
- `native_decide` only on structure (Struct.lean): size, router shape (empty
  OSPF/IS-IS/statics/generated/aggregates/announcements/external peers/add-path, multipath
  off, export from BGP RIB, the configured connected routes' distance/metric/flags and which
  is in the block), sessions and their connected /31s, `stepCheck`, edge0_0's BGP process,
  hostname and policy name; `cert_ok` on the CB-graph's chains. No route a BGP link carries is
  evaluated.
