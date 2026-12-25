verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (3231 lines of Lean).

- CB-graph: `graph : SystemCBGraph N.system (Announced N p S []) Idx {}` (Graph.lean:78), concluded by
  `eventuallyStable` in `FatTree.Trial.main`; connectivity from `chainOk`, checked by `native_decide`.
  Indices `conn` (next hops resolve) and `sel` (a best route for `p`); roots `conn` everywhere and
  `sel` at the cores; edges over the links down that let the tenants' routes through.
- No own induction toward stability (the inductions are over fuel and lists in the evaluator's
  lemmas and in `qsort`).
- Invariant: `Good`, a predicate on the 12 tracked communities and the AS path. No list of routes: a
  route is replaced by a representative with the same tracked communities, and the policies'
  agreement on the two is proved (`Sim.lean`, `Xfer.lean`); the checks run on the representatives
  for each of the 72 lists of tenants.
- `StepOk2.lean`, `NoErr.lean`: a copy of the library's step proof with the case of community lists of
  several entries. `QSort.lean` uses `import all` for the core library's private quicksort lemmas;
  it adds no axiom.
