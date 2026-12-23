verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K20-ValleyFreeDespiteFailures, 1607 lines).

- CB-graph: `graph H HL : SystemCBGraph` (Graph.lean, Live.lean, Main.lean) with indices
  `conn` (main RIB resolves neighbor addresses; edge0_0 holds its servers' connected route) and
  `sel` (exports a best route for dst). Roots: `conn` everywhere, `sel` at edge0_0 owning
  `conn`; CB-edges `sel -> sel` along e00->a0, a0->core, a0->e0, core->aggr, aggr->edge, owning
  the receiver's `conn`. Concluded by `eventuallyStable_chains` with k = 9 (Main.lean:54);
  failures handled by 10 link-disjoint chains per edge router (`findChains`, checked by
  `chainsOk` with native_decide).
- No induction of its own toward stability: Live.lean:85/99 and Render.lean:314 are list
  inductions (folds, path rendering).
- Symbolic interfaces: `KeepsBlockP` with one hand-written predicate per role (rendered AS path
  against a regex, DOWN membership, `Clean`, protocol/generated/nonRouting); edge0_0's connected
  or own originated route. Converged predicates on attributes and tables.
- Solver: `fitsTable` (all 8000 links + edge0_0's main-RIB export) and `deliverTable` (CB-edge
  links) by `link_classes` (Table.lean); edge0_0's redistribution by `route_vc` (Origin.lean).
- `native_decide` only on structure: processes and sessions, connected subnets of the
  configuration, `stepCheck`, hostnames/roles, edge0_0's process literals, chain certificates,
  regex word sets against tiers (`reOk`), the AS->tier table. No route a link carries is
  checked.
