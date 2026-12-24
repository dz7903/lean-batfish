# Notes: FatTree.Open.K20.reach

- date: Tue Dec 22 00:17 UTC 2026 — start.
- date: Tue Dec 22 01:20 UTC 2026 — whole proof written and checked by Lean, except the
  single `native_decide` (`Checks.lean`, `allB_true`); its computation evaluates to `true`
  with `#eval`.
- date: Tue Dec 22 01:21:28 UTC 2026 — DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds
  (`Checks` takes ~8 s) and `./check.sh trial open 20 Reach` reports "Your solution is okay!".
  Nothing remains.

## Structure

- `Data.lean` — computed data and Boolean checks:
  - `Utab`/`U i`: every route router `i` may ever hold for `dst` (closure of base routes,
    redistribution and export/import over every session, 8 rounds; it is a fixpoint).
  - `propB N r l`: every BGP route of `U sender` for `dst` is exported over `l`, imported by
    `r`, and its next hop is covered by a connected route of `r` (`connB`).
  - `depthTab`: BFS depth from `edge0_0` (index 300) over links passing `propB`;
    `liveB`: every router other than `edge0_0` has a `propB` link from a smaller depth.
  - `originB`: `edge0_0` has a connected route for `dst` that its `network` statement
    redistributes into BGP. `plainB`: no announcements, no aggregates.
  - `wanB`: every session with a peer outside the network imports through a policy whose
    first and only statement is `if match INTERNAL then return false …`, and `INTERNAL`
    permits `dst`.
  - `allB`: all of the above, `stepCheck`, `blockRouterCheck` (with an empty menu), all
    routes of `U` for `dst` are `FromOrigin`, and `routers[i].index = i`.
- `Checks.lean` — `allB = true` by `native_decide` (the only computation).
- `Wan.lean` — symbolic: the `FROM-WAN` shape rejects every route in `INTERNAL`, whatever
  its other attributes (`import_reject`).
- `Lemmas.lean` — generic: connected routes (distance 0, metric 0) are always in the main
  RIB; BGP candidates are of protocol BGP/iBGP; `localBest` keeps a route of each network;
  a variant of `exports_mem` for sessions that advertise inactive routes; the origin's
  redistributed route is a candidate.
- `Main.lean` — for any network `N` with `Facts N`: the invariant `KeepsBlock blk (U i)`
  holds at all times (library `step_block`; the WAN part of the check is discharged by
  `import_reject` instead of a menu); one update puts the connected routes in the main RIB;
  an update reading a `Good` upstream neighbor (selects a BGP route for `dst`) is `Good`;
  the origin's update is `Good` once its main RIB has its connected routes.
- `Temporal.lean` — fairness: eventually-forever facts propagate through reads
  (`reads_EF`), an update property holding from some time gives eventually-forever
  (`stable_EF`), and finitely many such facts combine.
- `Proof.lean` — strong induction on depth, then the requirement: `Good` gives a selected
  route; the invariant puts every selected `dst` route in `U`, all checked `FromOrigin`.
- `Solution.lean` — instantiates with `network`.
