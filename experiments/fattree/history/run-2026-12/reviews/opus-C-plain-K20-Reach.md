verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K20-Reach, 1559 lines).

- Eventual stability by `(graph ...).eventuallyStable` (Graph.lean:60, `reach_of`) on
  `graph : SystemCBGraph N.system (Quiet N) Pr {}` (Graph.lean:31), targets `(v, sel)` for every
  router; connectivity by `connB` (closure of roots and edges) under `native_decide`.
- The CB-graph is the argument: predicates `conn` (session next hops resolve; edge0_0 holds its
  connected route) and `sel` (a best path of the converged shape that is advertised, and only
  converged-shape best paths in main). Roots: `conn` at every router, `sel` at edge0_0 with own
  `[conn]`. Edges: `sel parent(v) -> sel v` with own `[conn]` over the link from a neighbor one
  hop closer (`parentLink`). Obligations `conn_update`, `sel_root`, `sel_edge` (CB.lean).
- No induction of its own toward stability: the only `induction` (Helpers.lean:82) is over a
  list.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P (role v)) ∧ AllFwd`, `P`/`Conv` written by
  hand on attributes (protocol, admin, MED, weight, local pref 100, origin AS via opaque `Orig`,
  no-advertise/no-export absent, AS-path length vs. the role's distance and a literal regex of
  shortest paths). Converged predicates on attributes and tables.
- Solver: every link (keep on all links, deliver on links one hop closer, main-RIB export from
  edge0_0) by `link_classes` (V20.lean, 12010 conditions in 510 classes); selection by
  `dominates_vc` (Dom.lean); edge0_0's redistribution by `route_vc_prepare` + `crush` (I20.lean).
- `native_decide` only on structure: `structOk`, `connStructOk` (no IGP, nothing else in the
  block, next hops in connected subnets, distinct session addresses), hostnames, edge0_0's index
  and policy names, `exportBgpFromBgpRib`, CB-graph connectivity (`connB`).
