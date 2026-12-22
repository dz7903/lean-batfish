verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-irregular-K12-ValleyFreeDespiteFailures, 763 lines).

- Eventual stability by `(graph hc).eventuallyStable_chains` with k = 5 (Graph.lean:394, `main`)
  on `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:369); six link-disjoint
  chains per edge router found by `findChains` and checked by `chainsOk` under `native_decide`
  (`sol_chains`). Failed links are handled by the chains; `bothWays` side condition from
  `noSelf`.
- The CB-graph is the argument: predicates `conn` (connected routes resolve), `orig` (edge0_0's
  connected dst route in main), `has` (a best BGP dst route). Roots: `conn` at every router,
  `orig` at edge0_0, `has` at edge0_0 with own `[orig]`. Edges: `has u -> has v` with own
  `[conn]` over every BGP link u -> v whose export/import passes every dst route of `U u`
  (`linkOk`, 847 edges); targets `has` at the 72 edge routers. Obligations `conn_update`,
  `orig_update`, `has_root`, `has_edge` (Graph.lean), proved generically for any network passing
  `checksB`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:69,
  `localBest_net`) is over a folded list; `iter 12` is the bounded closure computing `U`.
- Property: `has` gives a selected dst route; every selected dst route lies in `U i` by the
  invariant, and `checksB` checks each is valley-free (`valleyFreeB`, up-then-down tiers).
- Invariant: computed finite route sets (`KeepsBlock blk (U v)` with `AllFwd`), closed by
  `checksB` under `native_decide`, which RULES-b.md leaves free.
