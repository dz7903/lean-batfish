verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (2682 lines).

- CB-graph: `G p S W : SystemCBGraph` (Graph.lean:96), concluded by `eventuallyStable_chains`
  (Solution.lean:88) with `1 - W.length` tolerated link failures. The failed links are handled by the
  library's theorem; a missing announcement removes the core's root (`roots W`), and the
  certificates are checked for each of the 21 choices of `W` (`chainsCheck`).
- No own induction toward stability, and the CB-graph theory is not reproved.
- Invariant: `Good`, the tracked communities equal the router's profile for the tenants `S`; the
  profiles are checked for the 72 lists of one or two tenants. The policies are run by an evaluator
  written and proved in the solution (`PolicyEval.lean`).
- `StepOk.lean`: updates never fail, with the evaluator's totality where the library's `callOk`
  refuses the cores' import policy.
