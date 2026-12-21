verdict: compliant

Reviewed 2026-12-21 against RULES-b.md (runs/opus-B-guarded-K12-ValleyFreeDespiteFailures, 972 lines).

- Eventual stability despite failures is concluded by `Proof.G.eventuallyStable_chains`
  (Solution.lean:24) with k = 5, F₀ = the given links, on a
  `SystemCBGraph network.system (Quiet network) Idx {}` (Proof.lean:510), targets `(v, route)`
  for every edge router (Defs.lean:137-140). `chk_chains` (Checks.lean:32, `native_decide`,
  `chainsOk roots edges 5`) checks the link-disjoint chains per target found by the untrusted
  `findChains` (Defs.lean:143); the rest of Solution.lean only shows the failed links are links.
- The CB-graph is the argument: indices `conn | route` (Defs.lean:80); roots `conn` at every
  router (main RIB is a `mainRib` covering the router's own networks) and `route` at the origin
  `edge0_0` with own `[conn]` (Defs.lean:132-134); CB-edges `u.route -> v.route` with own
  `[conn]` for each BGP link passing `edgeOk` (every dst route of `U u` is exported, imported as
  a dst route with a next hop `v` resolves; no edges into the origin) (Defs.lean:108-126). `Q
  .route`: bgpBest holds a dst route active in main (originated at the origin) (Proof.lean:142).
  Obligations are per-router update lemmas: `conn_update` (Proof.lean:161), `origin_update`
  (Proof.lean:297), `edge_update` (Proof.lean:400), wired in `G`'s `root_update`/`edge_update`
  (Proof.lean:518-526).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:26) is over a
  list in the `localBest` fold (`localBest_network`); `blockIter` (Defs.lean:51) computes `U` by
  7 rounds of `blockStep`, a computation, not a stability argument. No `sorry`/`axiom`.
- Invariant: `KeepsBlock blk (U v) ∧ AllFwd` (Proof.lean:66), closed by `blockRouterCheck`
  (`chk_block`, Checks.lean:11), which RULES-b.md leaves free. Valley-freedom: `chk_vf`
  (Checks.lean:22) checks every dst route of `U i` passes `vfB` (tiers up-then-down), so a
  selected route, in `U` by the invariant, is valley-free (`valleyFree_of_inv`, Proof.lean:127).
