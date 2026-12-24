# NOTES — FatTree.Guarded.K40.valley_free_despite_failures

date: Wed Dec 23 14:25:50 UTC 2026 (start)

## Approach (plan)
- Safety (valley-free): block invariant `KeepsBlock (· == dst) (U i)` with a computed finite
  set U i of routes for dst per router (closure of origination + export/import), checked by
  `native_decide` via `Network.blockRouterCheck`; then every route of `U i` is checked
  valley-free by computation.
- Liveness (edge routers select a route): along one of k/2 = 20 link-disjoint paths from
  edge0_0 that avoids the <= 19 failed links, each router eventually always holds a best route
  for dst.

date: Wed Dec 23 14:47 UTC 2026 — generic argument done
- `Dyn.lean`: eventually-always lemmas for runs (`eventually_of_updates`, `read_eventually`).
- `Pigeon.lean`: fewer failed links than pairwise link-disjoint paths leave a clean path.
- `Live.lean`: one router's update: originating (`hasBest_origin`) and receiving
  (`hasBest_recv`) a best path for the destination; `Started` states.
- `Checks.lean`: the closure `Ut` of routes for dst per router, and Bool checks with soundness.
- `Main.lean`: `main_generic`: any network passing the checks (`Facts`) satisfies VF.
- Remaining: instantiate `Facts` for K40 by one `native_decide` (cost of the closure!).

date: Wed Dec 23 14:50 UTC 2026 — full instantiation written
- `Inst.lean`: `checkTop` (all checks as one Bool) and `facts_of_top`.
- `Solution.lean`: one `native_decide` on `checkTop network Ut`, then `main_generic`.
- Design point: `Ut` (the closure) contains, at `edge0_0`, its connected route too (KeepsBlock does
  not separate main from BGP tables); `HasBest` therefore records `nonRouting ∨ admin ≠ 0`, and
  `bgpCandidates_admin` shows edge0_0's best paths are never that connected route.
- Sanity check on the 4-pod model: every check passes (with only 1–2 paths per edge there).

date: Wed Dec 23 14:56 UTC 2026 — DONE
- `lake build experiments.fattree.runs.trial.Solution`: builds in ~2.5 min (the single
  `native_decide` on `checkTop network Ut`, closure included, takes most of it).
- `./check.sh trial guarded 40 ValleyFreeDespiteFailures`: audit ok, comparator
  "Your solution is okay!" (axioms: propext, Quot.sound, Classical.choice, native_decide aux).
- Nothing remains. Note: under `lake env lean` (no precompiled dynlibs) the closure takes many
  minutes; under `lake build` the library code runs natively and it is fast.

## Proof outline
1. Invariant (every time, every router): `KeepsBlock (· == dst) (Ut i)` and `AllFwd`
   (`always_inv`, from `step_block`/`step_fwd`/`update_ok`).
2. Valley-free: a selected route is in `Ut i`, and every route of `Ut i` is checked valley-free
   (`valleyB`, AS tiers by `tierNum`, checked equal to `tierOfAs` on all routers' ASes).
3. Liveness: `edge0_0` eventually always has a best path (`hasBest_origin`); along a chain of
   working sessions whose transfer checks pass, so does the next router (`eventually_link`,
   `hasBest_recv`). Each edge router has 20 pairwise link-disjoint chains from `edge0_0`
   (via `aggr0_i`, `core<20i>`, `aggr<p>_i`), so with <= 19 failed links one is clean
   (`exists_clean`); `uniform` takes the max time over all routers.
