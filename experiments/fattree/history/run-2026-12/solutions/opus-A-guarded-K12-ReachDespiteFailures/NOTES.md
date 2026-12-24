# NOTES — FatTree.Guarded.K12.reach_despite_failures

## Approach
- Invariants (per router, `run_invariant_adm`): `KeepsBlock blk (U j)` for the block {dst}
  with `U` computed as a fixpoint (checked by `blockRouterCheck`, native_decide), `AllFwd`.
- `BaseIn`: after a router's first update its main RIB has a route for each connected prefix
  (so next hops of neighbours resolve).
- Liveness: if a neighbour k eventually always selects a dst route, the link k→j is not
  failed and every route of `U k` exports/imports over it (certified, native_decide), then j
  eventually always selects one. All sessions have `advertiseInactive`, so every best path is
  exported.
- Links partition into 6 groups (by aggregation index). ≤5 failures ⇒ some group intact,
  and inside every group every edge router is reached from edge0_0 by certified links.

## Log
- Fri Dec 18 06:09:53 UTC 2026: started, plan written
- Fri Dec 18 06:16:12 UTC 2026: Defs (U fixpoint, groups, certified links, reach sets: all edge routers reached in every group, evals OK), Lemmas (exports, localBest, originated cand), Sched (eventual lemmas, pigeonhole) compile
- Fri Dec 18 06:19:59 UTC 2026: Main.lean compiles: invariants, BaseIn, one-link propagation (good_update_link), origin (good_update_origin). Remaining: assembling the schedule argument
- Fri Dec 18 06:21:06 UTC 2026: DONE. Final.lean assembles the schedule argument; Solution.lean restates the theorem.
  `./check.sh trial guarded 12 ReachDespiteFailures` → "Your solution is okay!".

## Files
- Defs.lean: computed data (U fixpoint, grp, candB, certB, reachL) — evaluated only via native_decide.
- Checks.lean: Bool checks on the network proved by native_decide (stepCheck, fwd, block closure,
  sessions/advertise-inactive, admin distances, origin at edge0_0, reach in every group).
- Lemmas.lean: exports with advertiseInactive, localBest keeps every network, originated candidates.
- Sched.lean: eventual-property lemmas over schedules, pigeonhole on lists.
- Main.lean: invariants (KeepsBlock, AllFwd), BaseIn, one-step propagation lemmas.
- Final.lean: main_thm. Solution.lean: the challenge theorem.

## Status
Proved completely; no sorry/axioms; only native_decide auxiliary axioms.
Note: indexing `network.routers[i]` makes elaboration whnf `network` (max recursion);
`attribute [local irreducible] FatTree.Guarded.K12.network` avoids it.
