verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-guarded-K4-ValleyFreeDespiteFailures, 765 lines).

- Eventual stability despite failures is concluded by `graph.eventuallyStable_chains`
  (Proof.lean, `main`) with k = 1, F₀ = the given links, targets `(v, sel)` for every edge
  router; `certs_ok` (`native_decide`, `chainsOk roots edgesOf 1`) checks two link-disjoint
  chains per target (found by the untrusted `findChains`; edge0_0 uses its own root twice).
- The CB-graph is the argument: roots `conn` (next hops that `connOkB` names resolve) at every
  router, `orig` (edge0_0 has its connected dst route `c0`) and `sel` at edge0_0 (own `[orig]`);
  CB-edges sender -> v (prem `sel`, own `[conn]`, concl `sel`) for every BGP link passing
  `linkOkB` (every good dst route of the sender's `U1` is exported, imported, good, with a
  resolvable next hop), excluding edges into edge0_0. `Q .sel`: bgpBest holds a good dst route
  that is self-originated or active in main. Obligations `root_conn`, `root_orig`, `root_sel`,
  `edge_sel`, each about one update.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:49) is over a
  list in the `localBest` fold; `closeU` computes `U1`/`U2` (8 rounds).
- Invariant: `KeepsBlock blk1 (U1 v) ∧ KeepsBlock blk2 (U2 v)` (dst and the /31 link
  prefixes), closed by `step_block` with `blockRouterCheck` (`native_decide`), which RULES-b.md
  leaves free. Valley-freeness: `vf_ok` checks every dst route of `U1 i` passes `vfB`
  (tiers up-then-down), so a selected route, in `U1` by the invariant, is valley-free
  (`requirement_of`).
