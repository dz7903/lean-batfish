verdict: compliant

Reviewed 2026-12-25 against RULES-b.md and RULES-c.md (2429 lines).

- CB-graph: `graph : SystemCBGraph network.system (Announced network p S []) Bool {}`
  (Solution.lean:86), concluded by `eventuallyStable`; 29 literal edges, connectivity by
  `native_decide`. No own induction toward stability.
- Symbolic interfaces: `KeepsBlockP` with `CoreB`/`AggrB`/`EdgeB` (Defs.lean): marks, tenants as eight
  free Booleans, `containsAs` facts.
- Solver: 64 theorems (Links.lean), one per directed link, 29 that deliver and 35 that keep, by
  `link_residual` and `staged_unfold`, the library's pipeline under `link_vc`; the WAN imports by
  `crush` after unfolding the policy (`wan_deliver_i`). `wan_ok_i` (the import does not fail, for any
  announcement) closes by `vcgen` alone; it says nothing about the route carried.
- `native_decide` on structure only (Facts.lean, Dispatch.lean): topology, sessions, connected
  routes, configurations by hostname.
