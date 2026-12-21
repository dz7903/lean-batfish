verdict: compliant

Reviewed 2026-12-21 against RULES-b.md (runs/opus-B-open-K12-Reach, 1016 lines).

- Eventual stability is concluded by `(graph hN).eventuallyStable` (Assembly.lean:65,
  `reach_of_checks`, used by Solution.lean:20), on a `SystemCBGraph N.system (Open N) Idx {}`
  (Assembly.lean:33) with targets `(v, route)` for every router; connectivity from
  `chainsOk ... 0` on `findChains` certificates (Graph.lean:56-59, checked in `allChecks`) and
  `connected_of_chainsOk` (Assembly.lean:69). check.log confirms the dependency on
  `SystemCBGraph.eventuallyStable`.
- The CB-graph is the argument: indices `nh | route` (Graph.lean:22); roots (`rootsOf`,
  Graph.lean:29) are `nh` at every router with no own predicates (BGP neighbor addresses resolve,
  connected dst route in main) and `route` at the origin `edge0_0` from its own `nh`; edges
  (`edgesOf`/`mkEdge`, Graph.lean:33-39; 864 links passing `linkOk`) are `u.route -> v.route`
  with own `[nh]`. The obligations are proved generically per router (`nh_update` Proof.lean:241,
  `root_update` Proof.lean:422, `edge_update` Proof.lean:360) and plugged into `graph`'s
  `root_update`/`edge_update` (Assembly.lean:42-52); the requirement follows from `Q route` of
  every router plus the invariant (Assembly.lean:71-82).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:145, `foldl_cover`)
  is over a list in a fold (the `localBest` coverage). `fixU` (Defs.lean:60) is a fuelled
  computation of the route table `Utab`, used only as data that `blockRouterCheck` then closes;
  it is not a stability argument. `native_decide` evaluates `allChecks` once (Graph.lean:64).
- Invariant: `KeepsBlock` of the destination's routes in the computed finite universe `U`
  (Proof.lean:21), kept by `inv_update` with the WAN-rejection lemma
  (`importRoute_reject_first`, Lemmas.lean:74) for external input, which RULES-b.md leaves free.
