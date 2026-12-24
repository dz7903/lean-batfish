# Notes: FatTree.Plain.K12.valley_free

**Status: proved.** `./check.sh trial plain 12 ValleyFree` reports "Your solution is okay!"
(audit, build, and comparator with only the permitted axioms and native_decide).

## Timeline
- Fri Dec 18 01:12:59 UTC 2026: start.
- ~01:2x: Policy.lean, Exports.lean, Checks.lean compile; checks evaluate to true.
- ~01:3x: refactored to be generic in the network N (terms that index into the concrete
  model make Lean unfold the huge literal: 10 s+ per elaboration).
- 01:37: Step.lean, Live.lean compile.
- Fri Dec 18 01:40:17 UTC 2026: Run.lean and Solution.lean compile; check.sh passes.

## Approach
The theorem is proved for **any** network `N` that passes two Boolean checks
(`Trial.valley_free_of_checks` in Run.lean); Solution.lean evaluates both checks on
`network` with `native_decide` (`Trial.allB` with the tables `distTab`/`Utab`, and the
library's `Network.stepCheck`).

1. **Safety (Step.lean).** Invariant `Inv` per router: every best BGP route for dst is `Good`:
   its AS path is a walk `G` in the session graph from a neighbor to edge0_0 (index 108),
   it has no communities and is not generated. At the origin it is its own redistributed route
   (empty path, nonRouting); elsewhere it is learned (weight 0, local preference 100, protocol bgp).
   Main-RIB routes for dst are base routes at the origin and BGP routes elsewhere; all routes
   are forwarding (`AllFwd`). Kept by every update (`step_inv`) and so at all times (`inv_all`).
   Key facts: the export policy accepts everything unchanged (`process_acceptAll`, by
   unfolding the interpreter); the exact form of a route after export and import
   (`learned_form`); the origin rejects every learned route, because every walk ends with
   its AS; the origin's redistribution is checked concretely (`originB`).
2. **Liveness (Live.lean, Run.lean).** Induction on the distance m ≤ 4 to the origin. Eventually
   forever, every router at distance ≤ m selects a dst route, and all its selected dst routes
   have AS-path length = distance (`Best`). Step: a router at distance m+1 reads (eventually,
   by fairness) a tight neighbor that is `Best` and its own main RIB after an update (next hops
   resolve: `MainOK`). The neighbor's shortest route is exported (sessions advertise inactive
   routes) and imported without loop. Walks are never shorter than the distance (`G_dist`), and
   learned routes tie before AS-path length, so the shortest candidates dominate
   (`selectBgp_dominant`, `beats_of_prefCmp`).
3. **Valley-free (Walk.lean).** A walk whose length equals the distance has, at each hop, tiers
   given by the table `u` (`G_tight`); for edge routers `u[i] ++ [0]` is one of [0],
   [0,1,0], [0,1,2,1,0] (checked), which are UpThenDown.

## Files
Policy.lean, Exports.lean (generic route-transformation lemmas); Checks.lean (tables and Bool
checks); Facts.lean (what the checks mean); Walk.lean; Step.lean; Live.lean; Run.lean;
Solution.lean.

## What remains
Nothing.
