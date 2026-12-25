verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (2953 lines of Lean).

- CB-graph: `graph : SystemCBGraph network.system (Adm p S W) P {}` (Solution.lean:27), concluded by
  `eventuallyStableExcept` in the theorem itself. Indices `conn` and `route`; roots `conn` everywhere
  and `route` at the cores that receive the announcement; edges over the links down open to `S`.
- Failures through the `Except` form: `conn_edge` finds a chain that avoids the failed links and
  cores among 4 disjoint core-aggregation-edge paths per edge router (`allCerts_ok`,
  `native_decide`), with the library's `exists_untouched`.
- No own induction toward stability (the inductions are over the lines of lists and in `qsort`).
- Invariant: `Good`, a predicate on the tracked communities and the AS path. No list of routes: the
  policies are run by an abstract evaluator written and proved in the solution (`Policy.lean`,
  `Links.lean`), checked on every link for each list of tenants (`linksOk_ok`).
- `Total.lean`: its own proof that every update succeeds, since the library's `stepCheck` is false.
  The four `elab` terms of `Qsort.lean` only name private constants of the core library; the macro
  `msimp` is a `simp` with fixed lemmas.
