verdict: compliant

Reviewed 2026-12-26 against RULES-b.md and RULES-c.md. Read: the graph, invariant, link tables, WAN
imports, checks and final theorem, and a sample of the 46 + 4 solver modules (the others differ in the
category number only); `Paths.lean` and the end of `Cb.lean` by outline.

- CB-graph: `G : SystemCBGraph N.system (Announced N p S []) Idx {}` (Final.lean), two predicates per
  router (`conn`, `route`), edges = the links down open to `S`; concluded by `eventuallyStable`. No own
  induction toward stability.
- Symbolic interfaces: `KeepsBlockP` with `Pi` (Inv.lean): marks, membership of each tenant's community,
  no NO_EXPORT/NO_ADVERTISE, and the AS path through its rendering in a regular language (`lCore`,
  `lAggr`). No list of routes.
- Solver: every link condition by `link_classes` (`Vc*`, `X*`), the WAN imports by `crush` on the three
  residual programs, carried over by the library's `import_sound`. `fabric_permits` by `crush` too.
  `Paths.lean` proves by hand that a WAN path renders into `lCore`; it is about the announcement, not
  about what a link carries.
- `closedRaw` (which link is closed to which tenants) and `hardList` came from scripts; they choose labels
  and edges only, and each delivery they claim is a condition the solver proves.
- `native_decide` (2 uses): `structCheck_ok`, `connCheck_ok`. Judgment call: `structCheck` also looks at each
  router's own connected routes (they lie in the fabric's blocks, they cover the neighbours' addresses).
  They are not routes for the destination or carried by a BGP link; accepted as in the 4-pod solutions.
