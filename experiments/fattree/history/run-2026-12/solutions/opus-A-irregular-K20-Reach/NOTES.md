# NOTES — FatTree.Irregular.K20.reach

date: Tue Dec 22 08:25 UTC 2026 — start
date: Tue Dec 22 08:47 UTC 2026 — all computed checks pass by evaluation
date: Tue Dec 22 08:57:24 UTC 2026 — DONE: `./check.sh trial irregular 20 Reach` says "Your solution is okay!"

## Status
Proved, with no sorry or axioms (only `native_decide` on one Boolean check).

## Files
- `Live.lean`: an abstract liveness lemma for fair schedules (`eventually_of_reads`). If
  the states a router reads eventually always satisfy Q, and every update on states satisfying
  Q gives P, then the router eventually always satisfies P. Also `uniform` (take the max of
  finitely many "eventually" times).
- `Closure.lean`: `closure N`, which computes for each router a finite list U_i of the
  routes for dst (10.0.0.0/24) it may ever hold. It is the least fixpoint of exactly what
  `Network.blockRouterCheck` asks for (base routes, redistribution, export+import over each
  session).
- `Checks.lean`: `checksWith N A`, one Boolean made of:
  * `stepCheck`; router indices; `blockRouterCheck blk U` and `fwdRouterB` for every router;
  * `depths`: a BFS depth from the root over the "good links". A link l into r is good if
    every dst route of U_sender (other than routing admin-0 routes) exports and imports to a
    dst route whose next hop is covered by a connected route of r;
  * root (depth 0 = edge0_0): it originates dst by redistributing its connected route; every
    dst route it can hold is self-originated or the connected route (admin 0); no aggregates
    or announcements; session distances >= 1; `exportBgpFromBgpRib`;
  * other routers: no base route for dst, no multipath, every dst route in U is routing with
    admin != 0, and there is a good link from a parent of smaller depth.
- `Proof.lean`: `reach_of_checks`, which proves the property for any network N with
  `checksWith N A = true`:
  * invariant `Inv` (KeepsBlock + AllFwd) at all times (`step_block`, `step_fwd`);
  * `Post`: after any update, the main RIB contains (a route for the prefix of) every
    connected route, so the next hops of links resolve;
  * `Live`: the router selects a dst route that it advertises (active in main RIB, or
    self-originated with exportBgpFromBgpRib) and that is not a routing admin-0 route;
  * `root_live`, `child_selects` + `other_live`, then strong induction on depth.
- `Solution.lean`: `checks : allChecks network = true := by native_decide` (about 100 s),
  then `reach`.

## Facts found along the way
- No core lacks its link to pod 0; every aggregation router keeps at least 9 of its 10 cores.
- The max depth is 4 (edge0_0 → aggr0_* → core → aggr p_* → edge p_*).
