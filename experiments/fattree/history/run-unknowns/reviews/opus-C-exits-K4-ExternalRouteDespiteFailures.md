verdict: compliant

Reviewed 2026-12-25 against RULES-b.md and RULES-c.md (1492 lines).

- CB-graph: `Sol.cbg : SystemCBGraph` (Solution.lean:48), concluded by `eventuallyStable_chains`:
  k = 1 when no announcement is missing, k = 0 when one core's is (its root is removed). No own
  induction toward stability.
- Symbolic interfaces: `KeepsBlockP (block p) (PS S v)` and `AllFwd`; `C` (marks, `NoAs`) and `Ten S`
  (Defs.lean, Inv.lean), predicates on attributes.
- Solver: one `link_classes` over 1120 conditions (Links.lean): for every link the interface, each
  tenant's community kept in both directions, and delivery on the links down. The WAN imports by
  `crush` (`wan_vc`, Wan.lean) after rewriting the community lists of several entries to membership
  tests.
- `native_decide` on structure (Facts.lean, Graph.lean): topology, sessions, connected routes,
  chain certificates. That the cores' import policy never fails is proved by unfolding (Sem.lean).
