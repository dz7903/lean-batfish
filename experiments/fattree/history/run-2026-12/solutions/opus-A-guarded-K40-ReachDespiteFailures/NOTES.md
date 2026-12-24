# NOTES — FatTree.Guarded.K40.reach_despite_failures

- Wed Dec 23 07:26:09 UTC 2026: started. Reading the spec and the lemma library.
- Wed Dec 23 07:35:40 UTC 2026: approach fixed.
  1. Safety: per router, a finite table `table` (Closure.lean) of every route for dst it can hold;
     invariant KeepsBlock (library Blocks.lean) + "every best path for dst is exportable" (keepB).
  2. Liveness: generic lemmas (Live.lean): eventually_of_updates, fresh_reads.
     Per update: origin edge0_0 always selects its own route once its main RIB has the connected
     route; a router reading over a working link a neighbor that selects a dst route selects one.
  3. Paths: every edge router has 20 link-disjoint paths from edge0_0; <=19 failures leave one.
  Live.lean and Lemmas.lean (exports_mem_keep, mainRib membership, localBest_network) build.
- Wed Dec 23 07:50:37 UTC 2026: Main.lean proves `main : allChecks = true → <the property>` with no sorry.
  Remaining: evaluate `allChecks` by native_decide (table computation is slow at k=40; profiling).
- Wed Dec 23 08:10:57 UTC 2026: fixed the origin link check (the connected route of edge0_0 is in its table): the
  invariant now also says every best path has a BGP protocol (bgpCandidates_proto), and links
  only need to carry BGP routes. `allChecks` evaluates to true (benchmark through lake build,
  with the native libraries: table ~50 s, all checks ~1-2 min). Building Solution with native_decide.
- Wed Dec 23 08:15:33 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds (~100 s, mostly
  native_decide), `./audit.sh` ok, and `./check.sh trial guarded 40 ReachDespiteFailures` prints
  "Your solution is okay!" (axioms: propext, Quot.sound, Classical.choice + native_decide's).

## Structure of the proof (all proved, no sorry)

- `Closure.lean`: `table`, for each router, a finite over-approximation of the routes for
  10.0.0.0/24 it can hold (base routes, redistribution, and every export/import over every
  session, iterated to a fixpoint; 656802 routes in total).
- `Lemmas.lean` (network-independent): `exports_mem_keep` (a kept best path is exported),
  main-RIB membership lemmas, `localBest_network`, `bgpCandidates_orig` (a redistributed
  route yields a candidate), `bgpCandidates_proto` (no announcements/aggregates/input ⇒
  every candidate is a BGP route).
- `Live.lean` (generic runs): `eventually_of_updates`, `fresh_reads`.
- `Update.lean`: checks `routerB`, `goodLink`, `originB`; per-update lemmas:
  `inv_update` (Inv = KeepsBlock in `table` + every best path for dst is exportable +
  every best path is BGP), `pm_update` (main RIB built from base routes, so link next hops
  resolve), `has_origin`, `has_link`.
- `Paths.lean`: `pathOf i m` (m < 20), the m-th path edge0_0 → aggr0_m [→ core(20m) →
  aggr<p>_m] → i; `hit`; `edgeB` (paths well formed, every link good, every link's `hit`
  is its own path, hence the 20 paths are link-disjoint); pigeonhole `surviving_path`.
- `Main.lean`: `allChecks` (all computed checks in one Bool) and
  `main : allChecks = true → property`: invariant at all times, origin selects its route
  eventually, propagation along a surviving path (links not in bothWays F are Fresh), finite
  max over all edge routers.
- `Solution.lean`: `allChecks_ok` by native_decide, theorem = `Trial.main allChecks_ok`.

Note: scratch evaluation with `lake env lean` interprets the libraries (~20x slower); use
`lake build` of a module to benchmark with the native libraries.
