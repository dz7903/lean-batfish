# Notes: FatTree.Irregular.K20.valley_free_despite_failures

date: Tue Dec 22 14:27:40 UTC 2026 — start

## Approach
1. Safety (valley-free): per-router invariant `KeepsBlock dst (U i)` (LeanBatfishLib `step_block`)
   with a computed finite set of routes `U i` for the destination at each router, checked by
   `native_decide` (`blockRouterCheck`); every route of `U i` is valley-free (native_decide).
2. Liveness (edge routers select a route): generic lemma: if `Q k` holds eventually forever
   for every dependency `k` of `i` whose link to `i` works, and an update of `i` with all
   dependencies in `Q` gives `Q i`, then `Q i` holds eventually forever. Chains
   edge0_0 -> aggr0_i -> core c -> aggr p_i -> edge p_x; pigeonhole over the 10 link-disjoint
   branches i (9 failures cannot cut all 10).

## Progress
- 14:48 computed checks pass: `U` (40420 routes) passes `blockRouterCheck` at all 500 routers,
  all routes in `U` valley-free; every edge has 10 link-disjoint branches with nonempty core sets.
- Framework.lean (spread lemma), Lemmas.lean (router-update facts), Net.lean (network-level
  invariant, e00 origination, chain step) compile without sorry.
- 14:56 DONE. `./check.sh trial irregular 20 ValleyFreeDespiteFailures` passes
  ("Your solution is okay!"). No sorry, no axioms beyond the permitted ones and native_decide.

## Files
- `Framework.lean`: `spread` — if every dependency `(k, Q_k)` of router `i` holds eventually
  forever, its link to `i` works, and an update of `i` turns the dependencies into `Q_i`, then
  `Q_i` holds eventually forever (under `FairExcept`).
- `Lemmas.lean`: facts about one update: connected routes in the main RIB (`Base`), receiving a
  neighbor's best path (`receive`), originating by redistribution (`originate`, with
  `localBest_net`), best path active in main RIB (`active_after`), candidates at edge0_0 are not
  its connected route (`cand_not_good`).
- `Net.lean`: generic checks (`routerCheck`, `chainOK`, `vfB`) with soundness, the invariant
  (`inv_update`), `act_e00` and `act_step` at network level.
- `Data.lean`: `U` (closure of routes for 10.0.0.0/24, semi-naive, ~30 s), the branch data
  (`coresOf`, `branchLinks`, `owner`), `allChecks`. `Checks.lean`: one `native_decide` (~80 s).
- `Count.lean`: pigeonhole (`classes_le`).
- `Solution.lean`: branch analysis (`some_alive`: with <= 9 failed links some branch j of the 10
  link-disjoint branches survives), chains of `ev_step`, and the theorem.
