verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-irregular-K20-ValleyFree, 804 lines).

- Eventual stability is concluded by `(graph N U hc).eventuallyStable` (Proof.lean:580,
  `valleyFree_of_checks`) on `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Proof.lean:523),
  targets `(v, .sel)` for every router; connectivity from the library's `closure` of
  `rootsOf`/`edgesOf` (8 rounds) checked under `native_decide` (`closure_ok`, Checks.lean:18)
  and read back by the library's `connected_of_mem_closure` (CBGraph/Indexed.lean:150).
- The CB-graph is the argument: predicates `Q` (Proof.lean:282) `conn` (every route of `U v`
  has its next hop resolved in the main RIB), `orig` (edge0_0's connected dst route is in
  main) and `sel` (a BGP dst route in bgpBest that is active in main, or self-originated and
  exported from the BGP RIB). Roots (`rootsOf`, Defs.lean:145): `conn` at every router, `orig`
  and `sel` with own `[orig]` at edge0_0. Edges (`edgesOf`, Defs.lean:152): `sel u -> sel v`
  with own `[conn]` over every BGP session into a non-origin router whose `linkOk`
  (Defs.lean:131) passes: every BGP dst route of `U u` is exported and imported into `U v`.
  `root_update` / `edge_update` are discharged by `conn_update` (Proof.lean:310),
  `orig_update` (Proof.lean:335), `sel_root` (Proof.lean:375) and `sel_edge` (Proof.lean:404),
  each a one-step argument on `Router.step`. No CB-graph theory is reproved; the proof is
  generic in `N`/`U` and instantiated by the checks.
- No induction of its own toward stability: the only `induction` (Proof.lean:29, `fold_keeps`)
  is over the list of a fold; the only recursion is the bounded 6-round closure `iterU`
  computing the invariant's route sets (Defs.lean:56). No time/router/distance induction, no
  well-founded recursion.
- Property: `sel` gives a selected dst route in bgpBest; every dst route held is in `U i` by
  `KeepsBlock`, and `routerCheck` checks every dst route of `U i` passes `vfB`, read back as
  `FatTree.ValleyFree` by `vfB_sound` / `utdB_sound` (up-then-down tier path).
- Invariant: `Inv` (Proof.lean:253) = `KeepsBlock blk (U v)` (computed finite route sets,
  closed by `blockRouterCheck`, kept by library `step_block`) and `AllFwd` (kept by
  `step_fwd`). `native_decide` (Checks.lean:12, 18) checks `routerCheck` on all routers
  (block check, `fwdRouterB`, `routerOkB`, valley-freeness, next-hop resolvability, origin
  facts at edge0_0) and the closure.
