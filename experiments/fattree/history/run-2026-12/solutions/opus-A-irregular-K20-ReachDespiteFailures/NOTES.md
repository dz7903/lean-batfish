# Notes: FatTree.Irregular.K20.reach_despite_failures

- Start: Tue Dec 22 10:08 UTC 2026

## Is it true?
Checked the configs: every pair (aggr0_i, aggr<p>_i) shares at least 9 cores of group i that
are linked to both (min over all i, p is 9). For an edge router of pod p ≠ 0 the 10 paths
edge0_0 → aggr0_i → c_i → aggr<p>_i → edge (one per i) are pairwise link-disjoint; in pod 0
the paths edge0_0 → aggr0_i → edge are. With ≤ 9 failed links one path survives. The
policies (prefix lists, POD as-path lists, DOWN community) let the route through on these
paths. So the theorem looks true.

## Approach
1. Updates never fail (`Network.stepCheck`, native_decide).
2. Invariant: every router keeps the block {dst} in a computed list `U i` (closure of what it
   can learn; `step_block` + `blockRouterCheck`, native_decide).
3. Liveness: eventually every router's main RIB is a `mainRib` containing its base routes;
   edge0_0 eventually always selects its own route; a router whose neighbor eventually always
   has an exportable best route for dst, over a working link checked by computation,
   eventually always selects one too.
4. Pigeonhole over 10 disjoint computed paths per edge router.

## Progress
- 10:28 Computed checks: U (closure, 40420 routes, fixpoint at 5 rounds), `blockRouterCheck`
  for all routers, `stepCheck`, and 10 disjoint working paths for every edge router: all true
  (evaluation ~4 min in the interpreter).
- 10:28 Proved (Lemmas.lean): `exports_mem'`, `localBest_nonempty`, `bgpCandidates_originated`,
  `kb_update`, `base_update`, `transfer`. Theory.lean: `propagate`, pigeonhole `exists_untouched`.
- 10:32 Done. `Main.lean` assembles the proof; `Facts.lean` evaluates the checks by
  `native_decide` (`allB_true`, `e00_lt`, ~35 s); `Solution.lean` states the theorem.
  `./check.sh trial irregular 20 ReachDespiteFailures`: audit ok, "Your solution is okay!".

## Files
- `Checks.lean`: the computed checks, for any network (`linkB`, `targetB`, `originB`, `chainB`,
  `indexB`, `blockB`, path disjointness).
- `Data.lean`: `U` (closure, 5 rounds) and the paths for this network; `allB`.
- `Lemmas.lean`: one router's update (`kb_update`, `base_update`, `origin`, `transfer`).
- `Theory.lean`: runs (`eventually_of_updates`, `propagate`, `uniform_bound`) and pigeonhole.
- `Main.lean`: the theorem from `allB = true`.

## What remains
Nothing: the theorem is proved, with no sorry and only the allowed axioms (plus native_decide).
