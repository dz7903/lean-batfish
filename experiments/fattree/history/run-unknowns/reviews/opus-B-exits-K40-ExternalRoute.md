verdict: compliant

Reviewed 2026-12-26 against RULES-b.md (3321 lines of Lean).

- CB-graph: `graph : SystemCBGraph N.system (Announced N p S []) Ix {}` (Graph.lean), concluded by
  `eventuallyStable` in `Sol.stable_of`; connectivity core-aggregation-edge from a computed check
  (`edgeReached`). Indices `conn` and `route`; roots `conn` everywhere and `route` at the cores;
  edges over the sessions one tier down that the policies open for `S`.
- No own induction toward stability (the inductions are over fuel and lists in the evaluator's
  soundness, the step proof and `qsort`).
- Invariant: `Inv`, a predicate on the tracked communities and the AS path. No list of routes: the
  policies are run by an abstract evaluator written and proved in the solution (`Abs.lean`,
  `Sound.lean`), checked on every session for the 36 sets of tenants.
- `StepOk2.lean`, `Tot.lean`: its own proof that every update succeeds, since the library's
  `stepCheck` is false. `qsort_private%` only names private constants of the core library; `psimp`
  is a `simp only` macro.
