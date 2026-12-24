# NOTES
- start: Thu Dec 10 03:07:30 UTC 2026

## Approach
- Block = {dst}. Safety: library `step_block` (Blocks.lean) with a computed fixpoint `U i`
  (routes for dst router i may hold; Defs.lean) and empty WAN menu. WAN input for dst is
  removed first: FROM-WAN's first clause rejects prefix-list INTERNAL (10/8 le 32), proved
  symbolically (Wan.lean, `importRoute_rejects`), so step(input) = step(filtered input).
- All routes in U are FromOrigin (computed) -> selected dst routes are FromOrigin.
- Liveness: layered "eventually forever" along tree edge0_0 -> aggr0_* -> cores/edge0_1 ->
  aggr p_* -> edges, using bgpCandidates_mem, selectBgp_nonempty, isActive_mainRib,
  resolvable_mainRib.
- Thu Dec 10 03:15:30 UTC 2026: Wan.lean done (policy rejection proved). blockRouterCheck holds (eval).
- Thu Dec 10 03:18:15 UTC 2026: Inv.lean done: run_inv (KeepsBlock + AllFwd at all times). Next: liveness (Live.lean).
- Thu Dec 10 03:23:15 UTC 2026: DONE. `FatTree.Open.K4.reach` proved; `./check.sh trial open 4 Reach` passes
  ("Lean default kernel accepts the solution. Your solution is okay!").

## Files
- Defs.lean: block `blk` (= dst), fixpoint `U` of possible dst routes per router.
- Wan.lean: `process_rejects` / `importRoute_rejects`: a policy whose single statement is
  `if prefix-list then [traceable [returnFalse]] else ...` rejects routes in the list
  (symbolic evaluation, any other attributes).
- Inv.lean: native_decide facts (blockRouterCheck, stepCheck, fwdRouterB, WAN policy shape,
  all U routes FromOrigin); `step_outside` (WAN dst input can be dropped); `run_inv`.
- LiveDefs.lean: computed liveness checks (`liveCheckB`, parent/depth tables).
- RouterLemmas.lean: `exports_mem'` (keep via self-originated or active), `localBest_network`,
  `bgpCandidates_originated`, `mem_mainRib_of_sameKey`.
- Step.lean: `main_shape`, `ready_update`, `good_update` (one update gives a dst route).
- Live.lean: `propagate` (fair schedules: eventually-forever propagates), `evF_good` by
  induction on depth.
- Solution.lean: assembles the theorem.

## Remaining
Nothing for this challenge. The only axioms are the standard ones plus native_decide's
auxiliary axioms (checked by comparator).
