# NOTES — FatTree.Irregular.K4.valley_free_despite_failures

- date: Thu Dec 10 11:58:55 UTC 2026 — start
- date: Thu Dec 10 12:04 UTC 2026 — safety (valley-free invariant) proved (`Safety.lean`)
- date: Thu Dec 10 12:12:49 UTC 2026 — full theorem proved; `./check.sh trial irregular 4
  ValleyFreeDespiteFailures` prints "Your solution is okay!"

## Status

**Done.** No `sorry`, no axioms beyond the standard ones and `native_decide`.

## Approach

Modules (in dependency order):

- `Defs.lean` — `blk` (the block {dst}); `U i`: the finite set of routes for the destination
  that router `i` may ever hold, computed as a closure (`iter network 7`) of base routes,
  redistribution, and export/import over every session (including main-RIB exports, as
  `bgpBlockB` requires). Bool checks `vfCheck`, `blockCheck`, `indexCheck`.
- `Safety.lean` — `Inv i x := KeepsBlock blk (U i) x` holds at all times
  (`run_invariant_adm` + library `step_block`, `update_ok`, all checks by `native_decide`).
  Every route of `U i` is valley-free (`vfCheck`), so every selected route is valley-free at
  every time, whatever the schedule (stale reads over failed links read past states, which
  satisfy the invariant too).
- `Generic.lean` — eventually-forever (`EvF`) lemmas for runs: a live router whose updates
  from time `T` on all give `Q` eventually satisfies `Q` forever; reads over fresh links.
- `Checks.lean` — computed facts: `hopB i l` (any BGP route for dst the sender may hold is
  exported, imported by `i`, and its next hop resolves via a connected route of `i`);
  `routerB` (exportBgpFromBgpRib, no multipath, shapes of the routes in `U`); facts about
  `edge0_0` (originates dst from its connected route; imports no dst route; no
  announcements/aggregates); `goodList F n`: routers reached from `edge0_0` over links not in
  `bothWays F` with `hopB`; `failuresOk`: for no failure and for every single linked pair
  (a,b), all edge routers are in `goodList F 4`.
- `Lemmas.lean` — `mem_mainRib_min` (connected routes, key (0,0), always in the main RIB),
  `localBest_network`, `exports_mem'` (export of a self-originated best path),
  `bgpCandidates_originated`.
- `Hop.lean` — `Conn` (main RIB built from offers including base routes; holds after any
  update), `Good` (selects a BGP dst route that it exports), and the hop lemma: reading a
  `Good` sender and its own `Conn` state, a router's update is `Good`.
- `Origin.lean` — `edge0_0`'s update is `Good` once its own read state has `Conn`
  (its best path must be the redistributed route: other candidate sources are ruled out).
- `Live.lean` — induction over `goodList`: every router in it is eventually `Good` forever,
  under any schedule fair except on `bothWays F` (self-reads are fresh since no router links
  to itself).
- `Solution.lean` — combines: edge routers eventually select a dst route; valley-freeness
  holds always.

## Remaining

Nothing.
