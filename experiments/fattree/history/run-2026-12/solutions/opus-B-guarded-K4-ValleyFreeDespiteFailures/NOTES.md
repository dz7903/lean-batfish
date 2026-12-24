# NOTES: FatTree.Guarded.K4.valley_free_despite_failures

## Approach
SystemCBGraph of `network.system`, conclusion from `SystemCBGraph.eventuallyStable_chains`
(k = 1 failed link, F₀ = the given links, two link-disjoint chains per edge router).

- Invariant (`Defs.lean`): `KeepsBlock blk1 (U1 v)` ∧ `KeepsBlock blk2 (U2 v)`, where blk1 = the
  destination, blk2 = the /31 link prefixes, and `U1`, `U2` are the finite closures of what each
  router can hold (computed by `closeU`). Preserved by `step_block` + `blockRouterCheck`
  (native_decide). Valley-freedom of every selected route follows from the invariant and
  `vf_ok` (every route of `U1 i` for dst is valley-free, by computation).
- Converged predicates `Idx`: `conn` (needed next hops resolve, a free root at every router),
  `orig` (edge0_0 has its connected route for dst, free root), `sel` (selects a good route for
  dst that its export keeps; root at edge0_0 with own [orig], edges over every BGP link that
  passes `linkOkB`, own [conn]).
- Checks by computation in `Checks.lean`.

## Log
- Thu Dec 10 02:00 UTC 2026: started.
- 02:10: all computational checks pass (Checks.lean); generic lemmas (Lemmas.lean) proved.
  Remaining: the VCs and assembly (Proof/Solution).
- 02:12: DONE. All VCs proved (`Proof.lean`: `root_conn`, `root_orig`, `root_sel`, `edge_sel`,
  `graph : SystemCBGraph`, `main`); `Solution.lean` states the theorem and applies `Trial.main`.
  `./check.sh trial guarded 4 ValleyFreeDespiteFailures`: audit ok, comparator accepts,
  CBGRAPH-FOUND `SystemCBGraph.eventuallyStable_chains`. Nothing remains.

## Files
- `Defs.lean`: closure `closeU` of candidate routes, blocks, `linkOkB`/`connOkB`, `Idx`,
  roots, edges (`edgesOf`, one per BGP link passing `linkOkB`), targets (edge routers, `sel`),
  chain certificates (`findChains`, untrusted), `vfB`.
- `Lemmas.lean`: generic: `localBest_network`, `bgpCandidates_originated`, `exports_mem'`.
- `Checks.lean`: native_decide facts (stepCheck, blockRouterCheck for both blocks, chainsOk,
  valley-freedom of every route in `U1`, ...).
- `Proof.lean`: invariant, predicates, VCs, CB-graph, final assembly.
