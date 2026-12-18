verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-open-K4-ReachDespiteFailures, 1031 lines).

- CB-graph: `graph : SystemCBGraph network.system (Open network) Pd {}` (Graph.lean), concluded
  by `graph.eventuallyStable_chains` with k = 1 (Solution.lean); targets `(v, sel)` for the edge
  routers, each ending two link-disjoint chains (`findChains`, checked by `chainsOk` with
  `native_decide`, `cert_ok`). Failures handled by the chains only.
- Roots `conn` (main is a `mainRib` with the base routes, so BGP neighbors resolve) at every
  router and `sel` (selects a BGP dst route it exports) at edge0_0 with own `[conn]`; CB-edges
  `sel -> sel` (own `[conn]`) over the 32 hand-listed `cbLinks` (edge0_0 -> aggr0_* -> edge0_1
  and cores -> other pods' aggregation -> their edges). Obligations `conn_update`,
  `root12_update`, `edge_update`. No own induction toward stability (no `induction` anywhere).
- Symbolic interfaces: `Inv v = KeepsBlockP (· == dst) (P v)`; `P` (Defs.lean) is hand-written
  per router: AS-path rendering equal to literal strings (one or a few per router, the drained
  aggr0_1's prepends included), community 65000:1, no-export/no-advertise, nonRouting,
  generated; edge0_0: its connected route or `Pb12` (self-originated, empty path). Not lists
  of routes computed from the network.
- Symbolic converged predicates: `Q` on tables (mainRib, bgpBest, active/self-originated).
- Solver: `link_classes keep_vc` (all 64 BGP links plus edge0_0's 2 main-RIB exports keep the
  receiver's interface), `link_classes deliv_vc` (on the 32 CB-edge links the sender's route
  arrives with the sender's address as next hop; used in `edge_update`, Lemmas.lean:134),
  origination by `route_vc` (Origin.lean), `FromOrigin` from the interfaces by `crush` on the
  regex (Iface.lean).
- WAN (`Open` inputs): the cores' external sessions import nothing for dst by the library's
  `rejectsNet` (`native_decide` on the import policy for the prefix, no route).
- Other `native_decide`: size, indices, hostnames, `structOk` (base/static/generated/OSPF/IS-IS
  outside the block, no add-path/multipath, neighbor addresses in connected /31s, `rejectsNet`),
  `facts12` (edge0_0's BGP process fields and its connected dst route, a configuration
  literal), `stepCheck`, `cbLinks` exist, `edges_ne`, chain certificates, `Regex.parse`.
