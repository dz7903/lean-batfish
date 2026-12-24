# Trial: guarded, K4, ValleyFree

Started: Thu Dec 10 00:14:42 UTC 2026

## Approach
SystemCBGraph with indices `conn` (connected routes resolve / own connected dst route in main)
and `sel` (router selects an exportable route for dst).
- Invariant: `KeepsBlock` for block {dst} with a computed universe `U` (fixpoint of
  export/import/redistribute), plus `AllFwd`.
- Valley-freeness: every route of `U` for dst is valley-free (checked by `native_decide`).
- Reach: CB-root at edge0_0 (origination), CB-edges along the valley-free tree.

## Status: DONE — proved, `./check.sh trial guarded 4 ValleyFree` passes
(audit ok, comparator accepts, `uses-cbgraph.sh` finds `SystemCBGraph.eventuallyStable`).

## Modules
- `Lemmas.lean`: generic update facts — `exports_mem'` (export of a best path kept because it
  is active *or* self-originated with `exportBgpFromBgpRib`), `localBest_network`,
  `bgpCandidates_originated`, `nonRouting_of_mem_mainRib`.
- `Checks.lean`: block `blk` = {dst}; universe `U` (fixpoint of origination + export/import,
  reached after 5 rounds, 6 used); `routerChk` (index, BGP present, `fwdRouterB`,
  `blockRouterCheck` — which makes `U` an invariant via `step_block` — admin distances,
  connected routes for session next hops, every `U` route for dst valley-free), `edgeChk`,
  `origChk`; all by `native_decide`.
- `Graph.lean`: `Inv` = `KeepsBlock blk U` ∧ `AllFwd`; `Q conn` (session next hops resolve,
  own connected dst route in main), `Q sel` (selects a dst route that is exported: active or
  self-originated, with admin ≥ 20 if routing); VCs `root_conn`, `root_sel` (edge0_0),
  `edge_sel` (u→v over a link: export/import computed over U u, next hop resolves by
  `Q v conn`, selection non-empty, the best is in main because other main routes are outside
  the block).
- `Solution.lean`: the `SystemCBGraph` `G`, connectivity of every `(v, sel)` by
  `native_decide` on `connected`, conclusion by `SystemCBGraph.eventuallyStable`; valley-freeness
  from the invariant (selected routes ∈ U, all checked valley-free).

Edges used (u→v): aggr0_i→cores, aggr0_i→edge0_1, cores→aggr p_i (p≠0), aggr p_i→edge p_x;
root at edge0_0 (index 12).
Finished: Thu Dec 10 00:26:09 UTC 2026
