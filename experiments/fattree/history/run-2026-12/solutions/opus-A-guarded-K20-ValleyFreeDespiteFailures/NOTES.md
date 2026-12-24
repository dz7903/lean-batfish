# Notes: FatTree.Guarded.K20.valley_free_despite_failures

Start: Mon Dec 21 22:40:42 UTC 2026

## Approach
- Safety (valley-free): invariant `KeepsBlock (· == dst) (U i)` from the library's
  `step_block`, with `U` computed by closing base routes under redistribution and
  export/import (`Compute.lean`), checked by `native_decide`. Every route of `U i` for dst
  is valley-free (checked by computation).
- Liveness (edge routers select a route): "eventually forever" propagation along paths
  edge0_0 -> aggr0_i -> core -> aggr_p_i -> edge_p_x. Sessions have `advertiseInactive`, so
  any best route is exported. 10 edge-disjoint paths per edge router; ≤ 9 failed links leave
  one intact.

## Files
- `Compute.lean`: `U` (closure of base routes under redistribution and export/import, 7
  rounds), the Boolean checks (`passB`, `stepB`, `pathsOf`, `pathsOkB`, `adminB`, `originB`,
  `allChecks`).
- `RouterLemmas.lean`: generic facts about one update (main RIB shape, next-hop resolution
  from connected routes, exports with `advertiseInactive`, redistributed candidates,
  `localBest` keeps networks).
- `Eventually.lean`: `ef_step`, the propagation of eventually-forever facts over fresh reads.
- `Pigeon.lean`: pigeonhole over pairwise disjoint paths.
- `UpDown.lean`: deciding `ValleyFree`.
- `Proof.lean`: checks by `native_decide`, the invariant, update lemmas (`qb_origin`,
  `qb_link`), path propagation (`ef_path`), surviving path (`survivor`).
- `Solution.lean`: the theorem.

## Status
- Mon Dec 21 23:03 UTC 2026: `lake build experiments.fattree.runs.trial.Solution` succeeds, no sorry.
  Running `./check.sh`.
- Mon Dec 21 23:04 UTC 2026: `./check.sh trial guarded 20 ValleyFreeDespiteFailures` passes
  (audit ok, comparator: "Your solution is okay!"). Nothing remains.

## Remarks
- `U` holds more routes than any run produces: for `edge0_0`'s connected route,
  `sendFitsB` also asks about `exportMainRibRoute`. It is still small enough for
  `native_decide`.
- The `native_decide` checks that use `U` are combined into one Boolean, `allChecks`, so that
  `U` is computed once.
