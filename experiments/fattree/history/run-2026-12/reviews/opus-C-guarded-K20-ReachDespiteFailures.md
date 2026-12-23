verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K20-ReachDespiteFailures, 1209 lines).

- CB-graph: `GuardedProof.graph : SystemCBGraph N.system (Quiet N) Nat {}` (CB.lean), concluded
  by `eventuallyStable_chains` with k = 9 and targets `(v, 1)` for every edge router. Roots: 0
  (neighbor addresses resolve) and 2 (connected routes in the main RIB) at every router, 1 at
  edge0_0 (own [2]); CB-edges `1 -> 1` over every link whose role pair is in `giveLabel`
  (own [0]). Failures handled by the library through 10 link-disjoint chains per edge router,
  found by `findChains` and checked by `chainsOk` (native_decide on the certificates).
- No induction of its own toward stability: the only `induction` (Glue.lean:373) is over a list
  in a fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P (role v))`; P0..P4 written by hand on
  attributes (rendered AS path against literal regexes, DOWN community, NO_EXPORT/NO_ADVERTISE,
  generated/nonRouting). Converged predicates on attributes and tables.
- Solver: keep table (all 8000 links), main-RIB table and give table by `link_classes`
  (K20Tables.lean); edge0_0's redistribution by `route_vc_prepare` + `crush` (K20Orig.lean).
- `native_decide` only on structure: indices, hostnames, process settings, connected /31s,
  edge0_0's router id / admin cost / policy names and its own connected base route,
  `stepCheck`, and the chain certificates. No route a link carries is checked.
