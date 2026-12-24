# NOTES — FatTree.Irregular.K12.reach

- 2026-12-18 23:45 UTC: start.
- 2026-12-18 23:56 UTC: route sets `U` computed; `blockRouterCheck` passes by evaluation.
- 2026-12-19 00:02 UTC: one-update lemmas (`Core.lean`) proved.
- 2026-12-19 00:04 UTC: **done** — `./check.sh trial irregular 12 Reach` reports
  "Your solution is okay!" (no sorry, no axioms besides the standard ones and native_decide's).

## Files
- `Data.lean`: computed data and Boolean checks.
  - `U i`: every route for the destination (10.0.0.0/24) router `i` can ever hold, computed
    as a fixpoint of base routes, redistribution and export+import over every session
    (5452 routes in all).
  - `linkOk N U r l`: every BGP route of `U l.sender` is exported over `l`, imported by `r`,
    and its next hop resolves via a base (connected) route of `r`.
  - `treeCheck`: every router but the root (`edge0_0`, index 108) has a link passing
    `linkOk` to a router of lower level (`lvl`, computed by BFS; max level 4).
  - `rootRouterOk`: `edge0_0` has the connected route for the destination, and its
    redistribution policy turns every routing route of `U` for the destination into a route.
  - `routerFacts`: `blockRouterCheck` (the library's invariant check), `fwdRouterB`,
    no announcements, no aggregates, all sessions advertise inactive routes, no add-path.
- `Lemmas.lean`: generic lemmas about one update (`localBest` keeps every network,
  candidates are BGP routes, origination by redistribution reaches the candidates, exports with
  `advertiseInactive`).
- `Core.lean` (generic in `N`, `U`): invariant `Inv` (KeepsBlock + AllFwd + best paths are BGP
  routes) kept by every update; `Res` (main RIB built from base routes) holds after every
  update; `update_sel_child` / `update_sel_root`: an update selects a dst route when the
  parent selects one (resp. at the root) and its own old main RIB has its base routes.
- `Run.lean`: dynamics. Invariant at all times (`run_invariant_adm`); `Res` from the first
  update on; fairness (live + fresh reads) gives, by strong induction on the level, a time
  after which every router selects a dst route forever; finitely many times combine.
- `Solution.lean`: the `native_decide` checks on the 12-pod network and the theorem.

## Remarks
- No failed links at pod 0, so every core has its link to `aggr0_(c/6)`, and every
  aggregation router of other pods keeps ≥ 5 cores: the tree exists.
- The proof does not need convergence: only that the parent's selected route (whatever it is,
  among `U parent`) always reaches the child.
