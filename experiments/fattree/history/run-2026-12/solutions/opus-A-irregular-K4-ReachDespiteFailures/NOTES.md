# NOTES — FatTree.Irregular.K4.reach_despite_failures

- start: Thu Dec 10 09:47:16 UTC 2026

## Approach
- Invariant (all times, any schedule): `KeepsBlock blk (U i)` (routes for dst among a computed
  finite set `U i`, library `step_block`) and `AllFwd` (library `step_fwd`).
- Liveness: `Live.lean` `evAlways_update`: if router i is live and reads fresh states of D
  that eventually always satisfy P, and an update from such states satisfies Q, then i
  eventually always satisfies Q.
- `Hd i`: main RIB = mainRib of something containing the base routes (after 1st update).
- `Gd i`: bgpBest has a dst route that the router exports (active in main, or originated
  locally with exportBgpFromBgpRib).
- edge0_0 gets Gd from Hd (origination); any other router i gets Gd from Hd i and Gd k
  over a link k→i that passes `linkOkB` (every dst route k may hold is exported, imported,
  and resolves).
- `checkReach` (native_decide): for every possible failed pair (a,b), the closure from edge0_0
  over ok, non-failed links contains every edge router.
- date: Thu Dec 10 ~09:57 UTC 2026 — Defs.lean (U, checks) all evaluate to true; Live.lean proved.
- date: Thu Dec 10 10:02:32 UTC 2026 — Lemmas.lean, Proof.lean: invariant, hd_update, gd_link, gd_e00 proved. Remaining: liveness assembly + closure.
- date: Thu Dec 10 10:06:01 UTC 2026 — DONE. `Solution.lean` proves `FatTree.Irregular.K4.reach_despite_failures`;
  `./check.sh trial irregular 4 ReachDespiteFailures` reports "Your solution is okay!".

## Files
- `Defs.lean`: `U` (fixpoint of dst routes per router), Boolean checks, the reachability closure.
- `Checks.lean`: the checks, by `native_decide`.
- `Live.lean`: generic liveness (`evAlways_update`, `evAlways_list`, `run_succ_active`).
- `Lemmas.lean`: `localBest_has`, `cand_of_orig`, `bgpCandidates_from'`, `exports_mem'`.
- `Proof.lean`: invariant (`inv_run`), `hd_update`, `gd_e00`, `gd_link`, `ev_closure`.
- `Solution.lean`: the theorem: picks the failed pair from `F` (at most one link), applies
  `ev_closure` with `checkReach` to every edge router, and takes the max of the times.

## Status
Everything is proved; no sorry, no axioms beyond those native_decide introduces.
