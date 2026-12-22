verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-plain-K20-ReachDespiteFailures, 1234 lines).

- Eventual stability by `(graph C N hc hs).eventuallyStable_chains` with k = 9 (Graph.lean:83,
  `reach_of_checks`) on `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:28);
  10 link-disjoint chains per edge router found by `findChains` and checked by `chainsOk`
  (`chainsB`) under `native_decide`. Failures are handled by the chains.
- The CB-graph is the argument: predicates `conn` (main is a main RIB holding the winning base
  routes) and `sel` (a best dst route, every one with AS-path size <= D). Roots: `conn` at every
  router, `sel` at edge0_0 with own `[conn]`. Edges: `sel u -> sel v` with own `[conn]` over every
  session with D v = D u + 1. Obligations in VCs.lean and Edge.lean (shortest-path dominance).
- No induction of its own toward stability: the only `induction` (Origin.lean:82) is over a
  folded list. The BFS in Defs.lean only computes the distance table `D` used to define the
  edges and the invariant; no property of the BFS is proved or used for convergence.
- Invariant: every dst route is `GoodAt` (BGP, empty communities, AS path `PathOk` with
  distances decreasing along it, length >= D), stated by hand; transfer facts proved by hand
  (AcceptAll, Transfer). `native_decide` checks `allB`, `stepCheck` and `chainsB`.
