verdict: compliant

Officially NOT accepted (solver timeouts in the official build, see check.log); reviewed because the same
check passed on 2026-12-26 when the solver modules were built one at a time (check-extra-sequential.log).
The recorded result stays "not accepted".

Reviewed 2026-12-26 against RULES-b.md and RULES-c.md. Read: definitions, tables, WAN imports, facts, final
theorem, the graph's definitions and the invariant's proof; the rest of `Graph.lean` by outline.

- CB-graph: `SystemCBGraph` in Solution.lean, two predicates per router (`conn`, `has`), chain certificates by
  `chainsOk` for the 72 tenant lists; concluded by `eventuallyStable`.
- Symbolic interfaces: `KeepsBlockP` with `Ifc` (marks, `ForTenants S`, ASes not on the path).
- Solver: links by `link_classes` in 11 tables, WAN imports by `staged_unfold` (the library's pipeline) on
  three residual programs, carried over by `import_sound`.
- `native_decide` on structure: indices, sessions, residual programs, chains, and the routers' own connected
  routes (same judgment call as for the 40-pod solution).
