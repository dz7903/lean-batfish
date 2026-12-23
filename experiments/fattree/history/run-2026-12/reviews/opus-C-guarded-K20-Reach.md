verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K20-Reach, 1055 lines).

- CB-graph: `Sol.graph : SystemCBGraph` (index Nat), concluded by `graph.eventuallyStable`
  (Proof.lean `reach`) with targets `(v, 1)` for every router. Roots: `QConn` (0) at every
  router, `QRoute` (1) at edge0_0; CB-edges `1 -> 1` along the delivery links between roles
  0->1, 1->2, 2->3, 1->4, 3->4, each owning `[0]`. The per-router update lemmas
  (`conn_update`, `root_step`, `edge_step`) are the CB-graph's obligations.
- No induction of its own toward stability: `conn1` (Proof.lean:566) inducts on a role bound
  only to build the `Connected` certificates; Lemmas.lean:60 is a list induction.
- Symbolic interfaces: `Inv v X = KeepsBlockP blk (P v) X ∧ AllFwd X`; `PR role` is written by
  hand on attributes (rendered AS path against regexes `reCore`/`reAggr` or a literal path,
  communities, receivedFrom, nonRouting, generated). Converged predicates on attributes and
  tables.
- Solver: interface preservation (`fitsVc`, 8010 links in 32 classes) and delivery
  (`deliverVc`) by `link_classes`; edge0_0's redistribution by `route_vc_prepare` + `crush`.
- `native_decide` (`allB_ok`, `e00B_ok`, `stepCheck_ok`) only on structure: sessions, process
  settings, empty IGP/statics/aggregates/announcements, hostnames, and base (connected) routes
  of the configuration: outside the destination except edge0_0's own connected route. No route
  a link carries is checked.
