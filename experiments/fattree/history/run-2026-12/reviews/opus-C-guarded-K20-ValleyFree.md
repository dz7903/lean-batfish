verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K20-ValleyFree, 1654 lines).

- CB-graph: a `SystemCBGraph` (Graph.lean, CB.lean) with indices `base` (connected routes in
  the main RIB; root at every router) and `sel` (selects and exports a BGP route for dst; root
  at edge0_0 owning `[base]`); CB-edges `sel -> sel` along the delivering links e00->a0, a0->c,
  a0->e0, c->ap, ap->ep, own `[base]`. Concluded by `SystemCBGraph.eventuallyStable`
  (CB.lean:142).
- No induction of its own toward stability: `conn_sel` (CB.lean:103) inducts on role depth only
  to build `Connected` certificates; Graph.lean:154/164 and VF.lean:10 are list inductions.
- Symbolic interfaces: `KeepsBlockP` with `PB`/`PR`/`PN`, hand-written on attributes
  (rendered AS path against repetition-free regexes per role, DOWN community, NO_EXPORT/
  NO_ADVERTISE, admin/metric/nonRouting, receivedFrom). Converged predicates on attributes and
  tables.
- Solver: keep conditions (8010 links) and delivery conditions (4000 CB-edge links) by
  `link_classes` (Links.lean); edge0_0's redistribution by `route_vc` / `crush` (Redist.lean).
- `native_decide` only on structure: router/session facts, base routes outside the destination
  or resolving next hops, edge0_0's origination settings, `parentsOk` (connectivity), size, and
  the regex words of each role's regex against the topology's tiers (`roleOk_all`): a fact
  about regex languages and topology, mentioning no route.
