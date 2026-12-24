# Notes: FatTree.Guarded.K20.reach

- date: Sun Dec 20 22:37:32 UTC 2026 (start)

## Approach (planned)
1. Invariant (LeanBatfishLib Model/Blocks `step_block`): every router's routes for dst are in a finite list U_i.
2. Liveness by layers: edge0_0 -> aggr0_* -> cores -> aggr p≠0, edge0_x -> edges p≠0,
   using StepOk (updates never fail), exports_mem, bgpCandidates_mem, selectBgp_nonempty.

## Status
- date: Sun Dec 20 ~22:55 UTC 2026 — generic proof done (Dyn, Routes, Update, Main compile, no sorry):
  `Trial.reach_of_checks : allChecks N U dist o D = true → EventuallyStable (Quiet N) N.init (Reach.Requirement N)`.
- Solution.lean: `checks : allChecks network U dist origin 4 = true := by native_decide` (about 10 s),
  `reach := reach_of_checks checks`.

## Modules
- `Dyn.lean`: fair schedules; `eventually_update(_all)`: a fact an update establishes from facts that
  hold eventually holds eventually.
- `Routes.lean`: `mem_mainRib_of_zero`, `exports_mem'` (export of a best path kept for export),
  `localBest_network`, `bgpCandidates_originated`.
- `Checks.lean`: computable `closure` (per-router list of possible dst routes; ~42k routes total, max 200),
  `linkB` (good link), `distances`, `originB`, `routerB`, `allChecks`.
- `Update.lean`: `conn_step`, `keeps_step`, `has_step`, `has_step_origin`.
- `Main.lean`: stages by distance from edge0_0, `reach_of_checks`.
- Note: edge0_0's list contains its connected route (admin 0); `bgpCandidates_admin` shows the BGP RIB
  never selects it, so `Has` carries `¬(admin = 0 ∧ nonRouting = false)`.

## Done
- date: Sun Dec 20 22:57:21 UTC 2026 — `./check.sh trial guarded 20 Reach`: "Your solution is okay!" (comparator, kernel check;
  axioms: propext, Quot.sound, Classical.choice, native_decide aux axioms). Nothing remains.
- Computed facts: closure total 42202 routes; distances from edge0_0 (index 300): aggr0_* 1, cores 2,
  aggr p≠0 and edge0_x 3, other edges 4; every router passes `routerB`.
