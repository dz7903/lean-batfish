verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-open-K4-Reach, 1112 lines).

- CB-graph: `cbGraph : SystemCBGraph network.system (Open network) Bool {}` (Solution.lean),
  concluded by `cbGraph.eventuallyStable` with targets `(v, true)` for every router;
  connectivity by `sel_connected` (`native_decide`, Graph.lean). Roots `false` (conn: main
  resolves every BGP neighbor's address; at edge0_0 also its connected dst route) everywhere
  and `true` (sel) at edge0_0 (own `[false]`); CB-edges `true -> true` (own `[false]`) over
  every BGP link whose roles pass `upDown` (edge0_0 -> aggr0_*, aggr0_* -> cores and edge0_1,
  cores -> other aggregation, those -> their edge routers). Obligations `conn_update`,
  `sel_root`, `sel_edge`. No own induction toward stability (Root.lean:59 is a list induction).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Iface (role v))`; `IfaceBgp` (Defs.lean) is
  hand-written per role: AS path rendering equal to literal strings (roles 0-2) or matched by
  regexes `reAggr`/`reEdge` (3, 4), community 65000:1, no-export/no-advertise, nonRouting,
  generated; `Iface 0` also admits edge0_0's connected route. Not route lists.
- Symbolic converged predicates: `Q` on tables and `IfaceBgp` of the selected route.
- Solver: `link_classes keepVc` (all BGP links keep the receiver's interface), `mainVc`
  (edge0_0's main-RIB exports), `deliverVc` (on the CB-edge links the sender's route gets
  through with the sender's address as next hop; used in `sel_edge`, Edge.lean:89). Origination
  by `route_vc` (Orig.lean). `FromOrigin` from the interfaces by `crush` on the regexes
  (Origin.lean).
- WAN (`Open` inputs): the cores' external sessions are shown to import no dst route by the
  library's `rejectsNet` (`native_decide` on the import policy's structure for the prefix, no
  route) and `import_none_of_rejects`. A configuration check, within the rules.
- Other `native_decide` (Facts.lean, Conn.lean, Inv.lean, Graph.lean): indices, size,
  `stepCheck`, hostnames, session flags, empty OSPF/IS-IS, block-free statics/generated/
  aggregates, edge0_0's BGP process fields, base connected /31s and edge0_0's connected dst
  route (configuration literals), CB-graph connectivity, `Regex.parse` of `reEdge`.
