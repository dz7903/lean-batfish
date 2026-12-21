verdict: compliant

Reviewed 2026-12-21 against RULES-b.md (runs/opus-B-guarded-K12-ValleyFree, 803 lines).

- Eventual stability is concluded by `(cbGraph F).eventuallyStable` (Proof.lean:373, in
  `valley_free_of`, used by Solution.lean:21), on a `SystemCBGraph N.system (Quiet N) Pred {}`
  (Proof.lean:340) with targets `(v, .has)` for every router; their connectivity from the chain
  certificates `chainsOk R E 0 v .has (findChains ...)` (Defs.lean:179, k = 0) via
  `connected_of_chainsOk` (Proof.lean:376), all evaluated once in `checksB` by `native_decide`
  (Solution.lean:17).
- The CB-graph is the argument: predicates `conn | orig | has` (Proof.lean:126); roots
  (`rootsOf`, Defs.lean:159) are `conn` at every router (peer addresses resolve), `orig` at
  `edge0_0` (its connected route `c0` is in main), and `has` at `edge0_0` with own `[orig]`;
  edges (`edgesOf`, Defs.lean:164) are sender `has` -> receiver `has` with own `[conn]` over every
  BGP link passing `edgeOkB`, into routers other than the origin. The obligations are proved per
  router (`conn_root` Proof.lean:194, `orig_root` :210, `has_root` :223, `has_edge` :259) in
  `cbGraph`'s `root_update`/`edge_update` (Proof.lean:351-367).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:21,
  `foldl_network`) is over a list in a fold of route networks; `closure` (Defs.lean:56) is a
  fuel-bounded computation of the route table `U`, not a stability argument; `native_decide`
  is used only for `checks_ok` (Solution.lean:17) and `e0_lt` (Defs.lean:188).
- Invariant: `KeepsBlock` of the destination's routes in the computed table `U`
  (`blockRouterCheck`, Defs.lean:186); valley-freeness of every route in `U` checked by
  computation (`vfB`, Defs.lean:140) and used at the conclusion (Proof.lean:383), which
  RULES-b.md leaves free.
