# NOTES

start: Fri Dec 18 13:59:08 UTC 2026

## Approach (milestone Fri Dec 18 14:11:44 UTC 2026)
- Block = {dst}. U i = closure of routes each router may hold for dst (Defs.lean, computed, ~12 per router).
- Safety: KeepsBlock (library Blocks.step_block) as per-router invariant (run_invariant_adm); the WAN
  input is handled by menu = the input itself + lemma Reject.process_rejects (FROM-WAN's first clause
  denies INTERNAL, which contains dst).  Valley-free: every dst route in U i is valley-free (computed check).
- Liveness: rank (e00=0, a0x=1, cores=2, ...), each router has a "live link" from a lower-rank
  router; Good(k) => Good(i) after an update reading fresh enough states; fairness timing argument.
- All computed checks pass (#eval): indexB procB wanB originB predB learnersB valleyB blockB.
- Fri Dec 18 14:22:32 UTC 2026: Safety (always_keeps), Routing helpers, Live (live_step, origin_step) proved. Remaining: fairness timing + assembly.

## Done (Fri Dec 18 14:24:37 UTC 2026)
`FatTree.Open.K12.valley_free` is proved, no sorry; `./check.sh trial open 12 ValleyFree` reports
"Your solution is okay!" (clean rebuild verified). Axioms: propext, Classical.choice, Quot.sound and two
native_decide axioms (allB_true, stepCheck_true).

Files:
- Defs.lean: blk, U, the closure computing the table Utab of possible dst routes per router.
- Checks.lean: Bool checks, generic in (M, T, R); allB_true / stepCheck_true by native_decide on the fat tree.
  Everything else is stated for any network M passing the checks, because elaborating terms such as
  `network.routers[i]` with the concrete network makes Lean try to evaluate it (max recursion).
- Reject.lean: a route map whose first clause is "match prefix list => return false" rejects that prefix.
- Safety.lean: WAN imports never yield dst routes; KeepsBlock invariant at all times.
- Routing.lean: helper lemmas (main RIB min-key membership, best path unique per prefix, export with
  keep via receivedFrom self, localBest keeps a route per network, candidates are not connected routes).
- Live.lean: Ready/Good; live_step (live link from a good sender) and origin_step.
- Timing.lean: fairness bookkeeping (persist after updates, uniform bound over routers).
- Main.lean: induction on rank; assembly into valley_free_of_checks.
