verdict: compliant

Reviewed 2026-12-26 against RULES-b.md (4205 lines of Lean).

- CB-graph: `graph : SystemCBGraph network.system (Announced network p S W) Bool {}` (Graph.lean),
  concluded by `eventuallyStableExcept` in `of_facts`. Index `false`: next hops resolve; `true`: a
  route for `p`; roots at every router and at the cores outside `W`; edges over the links whose
  policies pass a representative route.
- Failures through the `Except` form: `connected_of_cert` finds a chain that avoids the failures
  among 8 router-disjoint ones per edge router (`certAll_eq`, `native_decide`), with the library's
  `exists_untouched`.
- No own induction toward stability (the inductions are over lists and fuel in the evaluator, the
  step proof and `qsort`).
- Invariant: `GoodR`, a predicate on the tracked communities and the AS path. No list of routes: an
  abstract evaluator written and proved in the solution (`PolicyAb.lean`), checked on every session.
- `Qsort.lean`: two terms name private constants of the core library and two tactics unfold them with
  `unfoldTarget`, as `unfold` does. They use none of the forbidden functions, and the kernel checks
  the result.
