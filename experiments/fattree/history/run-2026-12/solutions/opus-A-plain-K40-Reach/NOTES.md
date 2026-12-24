# NOTES — FatTree.Plain.K40.reach

date: Tue Dec 22 19:51 UTC 2026 — start.

## Approach
Induction on the distance from `edge0_0` (0..4), with a per-router invariant on the BGP routes
for `dst`:
* invariant (holds at all times, `run_invariant`): every best route for `dst` at router `i`
  has an AS path whose segments are single non-confederation ASes, where the AS at position
  `k` belongs to a router at distance `≤ n-1-k` (`n` = path length), and `n ≥ dist i`;
  learned routes have weight 0, local preference 100; main-RIB routes for `dst` are BGP routes
  (or the connected route at `edge0_0`).
* progress: once all routers at distance `≤ d` stably select routes of length exactly `d`,
  a router at distance `d+1` receives a route of length `d+1` (its AS is not in it), and every
  candidate has length `≥ d+1`, so it selects routes of length `d+1` (`selectBgp_dominant`).
* config facts (eBGP everywhere, no policies besides Batfish's generated accept-all export
  policy, no add-path, advertise-inactive, ...) are checked per router with `native_decide`.

Files: `Generic.lean` (network-independent lemmas), `Solution.lean` (checks + instantiation).

## Progress
date: Tue Dec 22 20:10 UTC 2026 — generic argument fully proved (`Transfer.lean`,
`Generic.lean`, no sorry): `FatTreeReach.reach_of_check`. The same `Solution.lean` instantiated
on the 4-pod network (scratch copy outside the folder) proves `FatTree.Plain.K4.reach` with only
`propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axioms. The check evaluates
to `true` on the 40-pod network (`#eval`, ~85 s). Building the 40-pod solution.
date: Tue Dec 22 20:12 UTC 2026 — DONE. `lake build experiments.fattree.runs.trial.Solution`
succeeds and `./check.sh trial plain 40 Reach` reports "Your solution is okay!" (audit ok, the
kernel accepts; axioms: propext, Quot.sound, Classical.choice and the two native_decide
axioms of `ReachProof.check` and `ReachProof.asn_origin`).

## What is proved where
* `Transfer.lean`: the generated peer export policy accepts unchanged (`process_peerExport`);
  over a checked session a route without NO_ADVERTISE/NO_EXPORT is exported with the sender's
  AS prepended and imported iff the receiver's AS is absent (`transfer`); what a router sends
  is the export of a best path (`exports_from`, `exports_mem'`).
* `Generic.lean`: the computed check `netOkB` and its readings; candidate analysis
  (`cands_dst`); the invariant `Inv` is kept by updates (`update_inv`); progress at the origin
  (`origin_progress`) and one hop further (`step_progress`); runs and fairness
  (`eventually_of_updates`, `uniform`); the main theorem `reach_of_check`.
* `Solution.lean`: the AS → distance map `fD`, the origin's routes, the check by
  `native_decide`, and `FatTree.Plain.K40.reach`.

Nothing remains.
