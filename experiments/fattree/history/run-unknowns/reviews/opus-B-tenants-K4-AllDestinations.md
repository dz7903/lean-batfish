verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (2106 lines, 1455 of them a renamed copy of the library's NoFailure/StepOk).

- CB-graph: `graph D h : SystemCBGraph N.system (Quiet N) Nat {}` per destination (Stable.lean:212),
  concluded by `eventuallyStable` in `stable`; connectivity by `chainsOk` with k = 0. Predicates:
  the main RIB holds the connected routes (root at every router) and a best route for `d` (root at
  the origin, edges along links whose condition `edgeB` holds).
- No own induction toward stability.
- Invariant: `KeepsBlock` with a computed list of routes per router (`iterU`,
  `blockRouterCheck`), allowed in group B; the 8 destinations by one `native_decide`.
- The copies `NoFailure.lean`, `StepOk.lean` add the case of community lists of several entries,
  which the library's `csmOk` refuses. They are not CB-graph theory.
