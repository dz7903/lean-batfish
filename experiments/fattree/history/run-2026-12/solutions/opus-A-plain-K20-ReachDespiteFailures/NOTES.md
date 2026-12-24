# NOTES — FatTree.Plain.K20.reach_despite_failures

start: Sat Dec 19 07:46 UTC 2026
done:  Sat Dec 19 08:13 UTC 2026 — `./check.sh trial plain 20 ReachDespiteFailures` passes
       ("audit: ok", "Lean default kernel accepts the solution", "Your solution is okay!").

## Status
Fully proved, no `sorry`, no axioms beyond the standard ones and native_decide's.

## Approach
Everything is stated for a generic `N : Network` that passes computable checks; the checks are
decided for `network` by `native_decide` and the theorem is instantiated in `Solution.lean`.
(Stating lemmas about `network` itself makes the elaborator unfold the snapshot, so keep `N`
abstract.)

- `Checks.lean`: the concrete checks. Per router: no OSPF/IS-IS/statics/generated/aggregates/
  announcements/external peers, BGP RIB from the BGP RIB, no multipath; per link: eBGP, no import
  policy, export policy = call to `~BGP_COMMON_EXPORT_POLICY~` (which is `returnTrue`), allow-as-out
  `always`, no send-community, connected /31 route to the neighbor (admin 0, metric 0), distances
  `D` (from AS numbers via `dA`) differ by ≤ 1, links told apart by remote IP; base routes for dst
  only at edge0_0 (router 300), and what it originates for dst has an empty path, received-from
  self. `e00OkB`: edge0_0 has such a base route and originates it.
- `Transfer.lean`: the export policy is the identity (`process_id`); shapes of `preExport`,
  `postExport`, `importRoute`.
- `Paths.lean`: good AS paths `pathOkB d p` (every AS `a` has ≥ `dA a` segments after it, length
  ≥ d, path empty or contains edge0_0's AS); prepending keeps them; a path of length exactly
  `D k` cannot contain the AS of a router at distance `D k + 1` (no loop rejection).
- `Inv.lean`: safety invariant `Inv` (dst routes in bgpBest have good paths, no communities,
  not generated; dst routes in main are in bgpBest or base); `inv_update` — kept by every update.
- `Live.lean`: `Sel v` = main RIB built from base routes, some dst route selected and advertised,
  all selected dst routes of length `D v`. `sel_update`: neighbor one hop closer has `Sel` ⇒
  router's update has `Sel` (dominance by AS-path length; candidate from the same source has the
  right length). `sel_e00`: edge0_0 selects its own route.
- `Temporal.lean`: `evFor_of_reads` — eventually-forever properties propagate across fresh links
  to a live router.
- `Topo.lean` + `Main.lean`: for each edge router 10 shortest paths whose links carry labels
  0..9 (group of the aggregation router/core on the link); ≤ 9 failed links miss some label
  (pigeonhole), so one path is fully working; along it every router is `Good` and eventually
  forever satisfies `Sel`. Self-links do not exist, so every router reads itself freshly.
