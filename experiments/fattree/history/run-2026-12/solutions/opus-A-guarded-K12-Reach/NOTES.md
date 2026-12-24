# NOTES: FatTree.Guarded.K12.reach

Status: **proved**. `./check.sh trial guarded 12 Reach` reports "Your solution is okay!"
(audit ok, kernel accepts, axioms: propext, Quot.sound, Classical.choice + native_decide).

## Files
- `Defs.lean`: computed data and boolean checks, stated for any network:
  - `iterU`/`Uc`: for each router, the finite set of routes for the destination (10.0.0.0/24)
    it can ever hold (fixpoint of base routes, redistribution, export+import);
  - `bfs`/`parC`/`lvlC`: a BFS tree rooted at edge0_0 (levels 0..4) along links where *every*
    route of the parent's set passes export/import to the child, with a next hop in one of the
    child's connected subnets (`childB`);
  - `structB`, `blockB` (library `blockRouterCheck`), `fwdB`, `treeB`, `keyB` (away from the
    root, destination routes are routing, all with (admin, metric) = (20, 0), base routes
    outside the block), `rootB` (edge0_0's self-originated route dominates by `prefCmp`, and is
    originated from its connected route).
- `Checks.lean`: all checks by `native_decide` (~3 s).
- `Temporal.lean`: `evf_step`: if each router eventually always satisfies `Q k`, and an update of
  `i` from `Q`-states yields `Qi`, then `i` eventually always satisfies `Qi` (fair schedules).
- `Lemmas.lean`: `localBest` keeps every network, a same-key main-RIB lemma, `exports_mem'`
  (variant of the library's with the full export filter), facts on originated routes.
- `Steps.lean`: invariant `Inv` (block in `U i` + all routes forwarding), kept by every update.
- `Live.lean`: `Conn` (connected next hops resolve; root has its connected dst route in main),
  `Has` (selects a dst route that it advertises: active in main, or self-originated at the
  root); the update steps `conn_step`, `has_of_step_child`, `has_of_step_root`.
- `Main.lean`: `reach_generic`: any network passing the checks satisfies the property
  (induction on the tree level, `evf_step` at each router).
- `Solution.lean`: instantiates `reach_generic` with the fat tree and the checks.

Note: the generic formulation (variable `N`) avoids Lean ever unfolding the huge `network`
term (elaborating `network.routers[i]` directly times out in whnf).

## Timeline
- Fri Dec 18 04:50 UTC 2026: start.
- Fri Dec 18 04:57 UTC 2026: checks all pass by native_decide.
- Fri Dec 18 05:07 UTC 2026: invariant, Conn and child steps proved.
- Fri Dec 18 05:10 UTC 2026: root step, assembly; check.sh passes.
