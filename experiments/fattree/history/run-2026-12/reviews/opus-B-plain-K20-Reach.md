verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-plain-K20-Reach, 1329 lines).

- Eventual stability by `(graphOf ...).eventuallyStable` (Solution.lean) on
  `graphOf : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:62), targets `(v, reach)` for
  every router; connectivity from one chain per target (`findChains`, checked by `chainsOk`
  under `native_decide`, read back by the library's `connected_of_chainsOk`).
- The CB-graph is the argument: predicates `conn` (session addresses resolve in main; base dst
  routes held) and `reach` (a best dst route exists, every one with AS-path size <= dist v).
  Roots: `conn` at every router, `reach` at edge0_0 with own `[conn]`. Edges: `reach u -> reach v`
  with own `[conn]` over every session with dist u + 1 = dist v. Obligations `conn_update`,
  `origin_update`, `link_update` (VCs.lean), the last using `select_reach` for dominance.
- No induction of its own toward stability: the only `induction` (Step.lean:66,
  `foldl_keepsNets`) is over a folded list; the `Walk` invariant on AS paths is a predicate,
  not an induction over time or distance.
- Invariant: best dst routes are `Good` (BGP attributes, empty communities, AS path a `Walk`
  toward edge0_0), other main-RIB dst routes are base routes; closed forms of the `plain`
  transfer proved by hand (Policy.lean, Transfer.lean). `native_decide` checks `networkB`,
  `originB`, the size and the chains.
