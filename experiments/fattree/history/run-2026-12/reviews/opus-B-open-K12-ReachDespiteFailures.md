verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-open-K12-ReachDespiteFailures, 999 lines).

- Eventual stability is concluded by `(graph checks).eventuallyStable_chains` (Solution.lean:29-32)
  with k = 5, on a `SystemCBGraph N.system (Open N) Idx {}` (Proof.lean:396-397); targets are
  `(v, has)` for every edge router (`targetsN`, Data.lean:146-148), each with 6 link-disjoint
  chains from `findChains` (`cert`, Data.lean:164) checked by `chainsOk ... 5` (`chk_cert`,
  Data.lean:246). check.log confirms the dependency on `SystemCBGraph.eventuallyStable_chains`.
- The CB-graph is the argument: indices `conn | c0 | has` (Data.lean:105-111); roots (`rootsN`,
  Data.lean:131-133) are `conn` at every router (session next hops resolve), `c0` at the origin
  `edge0_0` (connected dst route in main) and `has` at the origin with own `[c0]`; edges
  (`edgesOfN`, Data.lean:135-142) are `u.has -> v.has` with own `[conn]` over every BGP session
  into a non-origin router whose exports of all `U` routes import with a resolvable next hop
  (`edgeOkN`, Data.lean:119-129). Obligations are proved generically (`root_conn` Proof.lean:118,
  `root_c0` :205, `root_has` :227, `edge_has` :314) and plugged into `graph` (Proof.lean:422-449);
  the requirement follows from `Q has` at the targets plus the invariant (`requirement_of`,
  Proof.lean:463).
- Link failures are handled by the CB-graph: the `F`/`bothWays` failures go straight into
  `eventuallyStable_chains` with `F.length <= 5` against 6 disjoint chains; `failed_links`
  (Proof.lean:484) only shows the failed pairs are real non-self links.
- No induction of its own toward stability: the only `induction`s (Lemmas.lean:9 `collect_filter`,
  Lemmas.lean:66 `localBest` fold) are over lists. `iterU` (Data.lean:60-64) is a fuelled closure
  computing the route universe `Uf`, used only as data that `blockRouterCheck` then closes
  (`chk_block`, Data.lean:229); it is not a stability argument. `native_decide` is used only for
  the finite checks (Data.lean:152, 229-247).
- Invariant: `KeepsBlock blk (U v)` plus `AllFwd` (`InvN`, Proof.lean:18), kept by `step_spec`
  with the symbolic WAN-rejection lemma (`process_rejects`/`importRoute_none`, Wan.lean:15,49)
  and input filtering (`step_filter`, Lemmas.lean:20), which RULES-b.md leaves free.
