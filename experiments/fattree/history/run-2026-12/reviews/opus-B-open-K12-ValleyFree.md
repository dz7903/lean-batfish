verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-open-K12-ValleyFree, 1117 lines).

- Eventual stability is concluded by `(graph ...).eventuallyStable` (Graph.lean:415, `stable`,
  used by Solution.lean:38 `valley_free`), on a `SystemCBGraph N.system (FatTree.Open N) Idx {}`
  (Graph.lean:369-372) with targets `(v, has)` for every router; connectivity from the library's
  `IndexedCBGraph.closure roots edges 8` containing every `(v, has)` (Data.lean:182-183, in
  `allOkB`) and `connected_of_mem_closure` (Solution.lean:39). check.log confirms the dependency
  on `SystemCBGraph.eventuallyStable` via `Trial.stable`.
- The CB-graph is the argument: indices `base | has` (Data.lean:82); roots (Data.lean:111-113)
  are `base` at every router with no own predicates (BGP next hops resolve) and `has` at the
  origin `edge0_0` from its own `base`; edges (`edgesOf`, Data.lean:99-106) are `src.has ->
  dst.has` with own `[base]` for each BGP link passing `linkOkB` (export/import of every route of
  `U src` lands with the link's next hop). The obligations are proved generically
  (`base_of_step` Graph.lean:168, `origin_has` Graph.lean:270, `edge_has` Graph.lean:306) and
  plugged into `graph`'s `root_update`/`edge_update` (Graph.lean:384-402); the requirement
  follows from `Q has` of every router plus the invariant (Solution.lean:46-52).
- No induction of its own toward stability: the only `induction` (Step.lean:295, in
  `localBest_network`) is over a list in a fold. `closure` (Data.lean:55-60) is a fuelled
  computation of the route table `Utab`, used only as data that `blockRouterCheck` then closes;
  it is not a stability argument. `native_decide` evaluates `allOkB` once (Solution.lean:18).
- Invariant: `KeepsBlock` of the destination's routes in the computed universe `U`, `AllFwd`, and
  routing main routes (Graph.lean:29), kept via `step_block'` (Step.lean:134) with WAN rejection
  (`importRoute_rejects`, Wan.lean:87; `wanOkB`, Data.lean:134); valley-freeness is a per-route
  computed check `vfB` over `U` (Data.lean:70, Data.lean:166) proved sound in Solution.lean:20-32.
  No link failures in this policy.
