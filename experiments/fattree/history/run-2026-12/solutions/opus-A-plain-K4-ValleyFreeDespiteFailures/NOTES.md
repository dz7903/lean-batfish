# NOTES — FatTree.Plain.K4.valley_free_despite_failures

- start: Wed Dec  9 20:56 UTC 2026
- 21:16 UTC: **done.** `./check.sh trial plain 4 ValleyFreeDespiteFailures` reports
  "Your solution is okay!" (no sorry, axioms: propext/Quot.sound/Classical.choice + native_decide).

## Approach

1. **Invariant (Blocks).** Block = the destination prefix 10.0.0.0/24. `Sol.U i` = every route
   for it that router `i` can ever hold, computed as a closure over export/import from
   edge0_0's originated routes (`Defs.lean`; 37k routes, ≤ 2720 per router: one per simple
   path, doubled by the main-RIB export variant). `blockRouterCheck` passes for every router
   (`Checks.lean`, native_decide), so `KeepsBlock` + `AllFwd` hold at all times (`Run.inv_all`).
2. **One update (`Update.lean`).** `G d x`: the router's best paths/main routes for dst all have
   AS-path length ≤ d, and one best path is sent on (active or self-originated).
   - `upd_origin`: edge0_0 whose old main RIB was computed by an update satisfies `G 0`.
   - `upd_learn`: router `i` ≠ edge0_0 reading neighbor `j` with `dist j + 1 = dist i` and
     `G (dist j)` satisfies `G (dist i)`: j's route is exported/imported and resolves; the
     candidate from j's source traces back (via `exports_inBlock`) to j's best/main routes,
     so it is short; shorter beats longer (`domB`, `selectBgp_dominant`).
   - Facts used are Bool checks over `U` (`linkB`, `exportB`, `domB`, `learnB`, `originB`, `valleyB`).
3. **Runs (`Run.lean`, `Solution.lean`).** `dist` = full-graph distance from edge0_0 (a lower
   bound on any path even with flapping failed links). For each failed-link set F (`[]` or any
   single pair, checked for all 400 pairs) `rob F` = routers with a shortest-path predecessor
   over a working link; all edge routers are in it (`robOk`). Strong induction on dist using
   fairness of working links and of self-reads (no self links), then every dst route of length
   ≤ dist at an edge router is valley-free (`valleyB`).

## Files
Defs (computations) → Checks (native_decide) → Lemmas (generic) → Facts → Update → Run → Solution.
Build of Checks takes ~40 s.
