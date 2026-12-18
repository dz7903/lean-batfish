verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-guarded-K4-ReachDespiteFailures, 705 lines).

- Eventual stability is concluded by `Proof.G.eventuallyStable_chains` (Solution.lean, theorem
  `reach_despite_failures`) with k = 1, F₀ = F and failed links `bothWays network F`, on a
  `SystemCBGraph network.system (Quiet network) Idx {}` (`G`); targets `(v, dst)` for every edge
  router (Defs.lean `targets`); two link-disjoint chains per target found by `findChains`
  (untrusted) and checked by `chainsOk roots edges 1` inside `allChecks` (`native_decide`).
- The CB-graph is the argument: predicate `conn` (next hops of `U v` resolve in main; v's base
  routes in the block are in main) is a root at every router; `dst` (bgpBest has an exported
  BGP route for dst: self-originated or active in a `mainRib`) is a root at edge0_0 (own
  `[conn]`) and a CB-edge src -> v (prem `dst`, own `[conn]`) over every BGP session for which
  `linkOk` holds (every BGP dst route of `U src` is exported and imported into `U v`), so the
  guarded filters prune the edges. Obligations: `step_inv`, `conn_step`, `origin_step`,
  `edge_step` (Solution.lean), each about one update.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:62,
  `foldl_cover`) is over a list in a fold; `iterU` (Defs.lean) computes the route sets `U`
  (7 rounds), not a convergence argument.
- Invariant: `KeepsBlock blk (U v) ∧ AllFwd`, closed by `step_block`/`step_fwd` with
  `blockRouterCheck`/`fwdRouterB` (`native_decide`), which RULES-b.md leaves free. Other
  computed checks (one `allChecks_ok`): `stepCheck`, index, BGP/multipath, sessions,
  `connB`, `baseB`, `originB`, `transitB`, `chainsOk`.
