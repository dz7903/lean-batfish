# NOTES — FatTree.Open.K20.reach_despite_failures

**Status: proved.** `./check.sh trial open 20 ReachDespiteFailures` → "Your solution is okay!"
(no sorry, no axioms beyond propext/Quot.sound/Classical.choice and native_decide's).

## Timeline
- 02:24 UTC start.
- ~02:35 explored model, configs, library (Blocks/BgpRoutes/BestRoutes lemmas).
- ~02:40 computed `U` (closure of dst routes); blockRouterCheck passes; Wan.lean proved.
- ~02:47 Live.lean (one-router lemmas), Sched.lean (schedule lemmas) build.
- ~02:53 Safety.lean, Reach.lean (hop / origin / tree induction) build.
- 02:56 Final.lean + Solution.lean build; check.sh passes.

## Approach
Files (all in this folder):
- `Defs.lean`: `U i` = finite list of routes for dst (10.0.0.0/24) router `i` may ever hold:
  closure from edge0_0's connected+redistributed routes under export/import over every session
  (also main-RIB exports, mirroring `sendFitsB`); 6 rounds (fixpoint reached at 5).
- `BlockWan.lean`: copy of the library's `step_block` where WAN input is not a finite menu but
  "every route imported from an external peer is outside the block".
- `Wan.lean`: FROM-WAN starts with `if match INTERNAL then return false`; proved by unfolding the
  policy interpreter that such a policy refuses any route in INTERNAL (`importRoute_of_wanOk`).
- `Safety.lean`: invariant `KeepsBlock dstB (U i)` at all times (generic `N`).
  ⇒ every selected dst route is in `U i`, and all of `U` is FromOrigin (computed).
- `Live.lean`: generic one-update lemmas: `exports_mem'` (export of a kept best path),
  `root_good` (origin selects its redistributed route), `child_best` (a route imported from a
  neighbor gets a dst best path), `active_of_best` (that best path is active in main),
  `ConnOk` (connected routes in main ⇒ next hops resolve), `localBest_network`.
- `Sched.lean`: eventually lemmas for live routers and fresh links.
- `Checks.lean`: planes (index i of the aggr end of each link; 10 planes partition the links);
  per plane j a tree rooted at edge0_0 (aggr0_j, core 10j, aggr p_j, edges); `parentOk`.
- `Reach.lean`: hop lemma, origin lemma, and `ev_good` (strong induction on rank along the tree:
  each router eventually always selects a dst route it sends).
- `Final.lean`: `main_generic` — pigeonhole gives a plane with no failed link (≤ 9 failures,
  10 planes), so its tree links are fresh; combine with safety.
- `Solution.lean`: instantiates with 10 `native_decide` facts about `network`.

## Lessons
- `lake env lean` does not load the native libs (evaluation interpreted, very slow); evaluate
  via `lake build` of a scratch module.
- Statements with `network.routers[i]` (Fin index) hit max recursion at elaboration: everything is
  stated for a generic `N` and instantiated at the end.
