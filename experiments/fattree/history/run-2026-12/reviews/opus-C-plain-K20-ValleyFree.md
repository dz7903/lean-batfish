verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K20-ValleyFree, 1658 lines).

- Eventual stability by `G.eventuallyStable` (Solution.lean:66, `valley_free_net`) on
  `G : SystemCBGraph net.system (FatTree.Quiet net) Bool {}` (Graph.lean:52), targets `(v, true)`
  for every router; connectivity by `closure roots edges 6` (`closure_ok`, Graph.lean:78) under
  `native_decide`. The requirement is read off `Inv` and `Qsel` at the fixed point
  (`requirement`, Solution.lean:40).
- The CB-graph is the argument: predicates `Qconn` (session next hops resolve; edge0_0's main RIB
  has its connected route for dst) and `Qsel` (a selected, sent route for dst of the role's
  shortest length; every selected / main-RIB route for dst has that length) (Edge.lean). Roots:
  `Qconn` at every router, `Qsel` at edge0_0 with own `[Qconn]`. Edges: `Qsel u -> Qsel v` with
  own `[Qconn]` over the first link from a neighbor one hop closer (`Label.down`, `edgesOf`).
  Obligations `conn_update`, `sel300_update` (Roots.lean), `sel_of_link` (Edge.lean).
- No induction anywhere in the run.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Iface (roleOf v)) ∧ AllFwd` (Inv.lean:29), `Iface`
  written by hand per role on attributes (generated, non-routing, weight 0, local pref 100,
  protocol bgp, learned, no NO_EXPORT/NO_ADVERTISE, origin AS on the path, `d ≤ length`, and
  `length = d →` a literal regex of the role's shortest paths). Converged predicates on
  attributes and tables.
- Solver: keep-the-interface on all links (`keep_vc`), edge0_0's main-RIB export (`main_vc`),
  delivery of a shortest route on links one hop further (`deliver_vc`, cvc5), all by
  `link_classes` (Vcs.lean); selection by `dominates_vc` (`dom_*`); edge0_0's redistribution by
  `route_vc_prepare` + `crush` / `route_vc` (`red_fits`, `red_some`, policy read from the
  snapshot by `config_eq_of_hostname` and `rfl`). Valley-freeness from the regex: rendering
  peeled and AS numbers bounded by `crush` (VfVcs.lean), AS-to-tier facts by `native_decide`.
- `native_decide` only on structure: `routerFacts_all` (index, no IGP/external peers/aggregates,
  no multipath, sessions to connected /31s with distinct addresses, only edge0_0 holds a
  configured connected route for dst, roles), `stepCheck_ok`, `fwd_ok`, `red300` (policy name),
  `edge_roles`, `tier_*` of AS numbers, router count and hostnames, CB-graph closure.
