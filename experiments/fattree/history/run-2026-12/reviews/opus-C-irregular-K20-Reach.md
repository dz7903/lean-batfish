verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K20-Reach, 998 lines).

- CB-graph: `SystemCBGraph network.system (Quiet network) Bool {}` (Graph.lean:278), concluded by
  `(graph hvc).eventuallyStable` (Graph.lean:316); connectivity by `closure … 7` with `native_decide`
  (`connCheck_ok`, Graph.lean:304).
- Roots: `false` (conn: main RIB resolves every BGP neighbor; edge0_0 holds its connected dst route)
  at every router; `true` (sel: a selected BGP route for dst) at edge0_0, own `[conn]`. Edges
  `sel -> sel`, own `[conn]`: edge0_0->aggr0_*, aggr0_*->core, core->aggr, aggr->edge,
  aggr0_*->edge0_*, discharged by `link_vc` from the solver's table (Graph.lean:219). The CB-graph is
  the argument.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:88) is over a list in
  `localBest`'s fold.
- Symbolic interfaces: `KeepsBlockP blk (Pn v) ∧ AllFwd` (Main.lean:357), `P` hand-written per role
  (Defs.lean) with regexes on the AS-path rendering (drained aggr0_1's prepends covered), DOWN,
  no-advertise/no-export. No route lists; converged predicates on tables and attributes.
- Solver: `link_classes table_vc : table` (Vcs.lean:13, 7848 conditions, 125 classes) for every BGP
  link and edge0_0's main-RIB exports (keep and deliver); redistribution at edge0_0 by `route_vc`.
- `native_decide` only on structure: `allCheck` (indices, sessions, no OSPF/IS-IS/external peers,
  statics/announcements outside the block, `fwdRouterB`, hostname bridge, configured connected
  routes), the origin's index/role, the redistribution policy's presence, closure. None checks routes
  a link carries.
