verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (3559 lines).

- CB-graph: `graph : SystemCBGraph network.system (Announced network p S []) Idx {}`
  (Solution.lean:26), concluded by `eventuallyStable`; connectivity by `native_decide`. Indices `conn`
  (next hops resolve) and `has` (a best route for `p`); roots `conn` everywhere and `has` at the cores;
  edges over links open to every tenant (cores 0 and 2), then to the edge routers.
- No own induction toward stability (the inductions are over fuel and lists in the evaluator's
  soundness and in `qsort`).
- Invariant: `Good`, a predicate on the tracked communities and the AS path. No list of routes: the
  routes are unknown. The policies are run by an abstract evaluator written and proved in the
  solution (`Abs.lean`, `Sound.lean`) on all sets of the 12 tracked communities (`Checks.lean`).
- `NoFailureK.lean`, `StepOkK.lean`: copies with the case of community lists of several entries.
