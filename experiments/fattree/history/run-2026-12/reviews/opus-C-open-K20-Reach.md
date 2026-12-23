verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-open-K20-Reach, 1224 lines).

- CB-graph: `Sol.G : SystemCBGraph network.system (Open network) Idx {}` (CB.lean:331), concluded
  by `G.eventuallyStable` (Solution.lean) with targets `(v, sel)` for every router; connectivity
  by `native_decide` on `closure roots edges 8` (CB.lean:356). The requirement follows from `sel`
  plus the invariant (`fromOrigin_of_P`).
- Roots: `conn` (neighbors' addresses and in-block base routes in the main RIB) at every router
  (`root_conn`); `sel` at edge0_0 with own `[conn]` (`root_sel`, redistribution ->
  `selectBgp_nonempty`). Edges `sel -> sel`, own `[conn]`, over every link labelled `deliver`
  (`edgesOf`, CB.lean:48), discharged by `edge_sel` from the solver's deliver triple. The
  CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Live.lean:118) is over a route
  list in `localBest`'s fold.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` (Inv.lean:356), `Pin`/`P` hand-written per
  kind (e00, edge, aggr0, aggrP, core; Defs.lean) on AS-path rendering (regexes `reOrig`,
  `reCore`, `reAggrP`), DOWN community, no-export/no-advertise, protocol, `generated`,
  `nonRouting`. No route lists. Converged predicates likewise on attributes and tables.
- Solver: `link_classes linkVcs : table` (Links.lean:10, 8010 links, 32 classes) for keep,
  deliver and edge0_0's main-RIB export. edge0_0's redistribution by `route_vc_prepare`, with a
  trivial `none.isSome` leftover closed by `simp`.
- WAN: the cores' import residual for dst is `Tree.ret false` (`bExt`, Facts.lean:58, computed by
  `resolveLink` and checked by `native_decide`), then `import_sound`. This is a fact about the
  import policy's configuration (no route is evaluated), comparable to `rejectsNet` in the K12
  review; within the rules.
- `native_decide` only on structure (Facts.lean): indices, config bridge, no OSPF/IS-IS/statics/
  aggregates/add-path/multipath, session senders and covering connected routes, edge0_0's
  connected base route as the only in-block base route, WAN residual, `stepCheck`, kinds,
  closure, `reOrig` parse. None checks routes a link carries.
