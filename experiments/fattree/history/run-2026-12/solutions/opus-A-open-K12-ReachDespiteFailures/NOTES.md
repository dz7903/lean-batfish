# NOTES — FatTree.Open.K12.reach_despite_failures

**Status: proved.** `./check.sh trial open 12 ReachDespiteFailures` → "Your solution is okay!"
(audit + comparator; axioms: propext, Quot.sound, Classical.choice, native_decide aux axioms).

## Timeline
- date: Fri Dec 18 12:34 UTC 2026 — started; read spec and library.
- date: Fri Dec 18 12:40 UTC 2026 — closure U computed; blockRouterCheck/stepCheck evaluate true.
- date: Fri Dec 18 12:43 UTC 2026 — WAN rejection, Safety variants, Checks, Invariant proved.
- date: Fri Dec 18 12:50 UTC 2026 — liveness step lemmas (Steps, Steps2) proved.
- date: Fri Dec 18 12:57:08 UTC 2026 — pigeonhole, chains, assembly; check.sh passes.

## Approach (module by module)
- `Defs.lean`: `blk = (· == dst)`; `Utab`/`U i`: the routes for dst router i may ever hold, a
  closure of export/import/redistribution over the sessions (computed, 8 rounds, a fixpoint);
  `pathsOf`: for each edge router, 6 paths from edge0_0, one per aggregation plane j
  (edge0_0→aggr0_j→edge0_x in pod 0; edge0_0→aggr0_j→core(6j)→aggrP_j→edgeP_x otherwise).
- `Wan.lean`: symbolic evaluation of the policy interpreter: a policy whose first clause is
  `if prefix-list nm then returnFalse` rejects every route the list permits; hence the cores'
  `FROM-WAN` import (INTERNAL includes 10.0.0.0/8) rejects every route for dst, whatever the WAN sends.
- `Safety.lean`: copies of the library's `bgpCandidates_block`/`bgpStep_block`/`step_block`
  with the finite-menu hypothesis on external input replaced by `RejectsExternal`.
- `Checks.lean`, `Checks2.lean`: native_decide facts (stepCheck, blockRouterCheck with U, router
  indices, WAN policy shape, FromOrigin on every dst route of U, origin router, no self links,
  for every edge router: 6 pairwise link-disjoint paths, each checked link by link).
- `Invariant.lean`: at every time every router keeps dst in `U i` and its main RIB is a `mainRib`.
  This gives the second conjunct (every selected dst route is in U, hence FromOrigin).
- `Live.lean`: generic `ea_of_deps`: if router i updates infinitely often, reads fresh states of
  routers whose predicates are eventually stable, and its update then establishes P, P is eventually stable.
- `Steps.lean`, `Steps2.lean`: an update yields `Boot` (base routes offered to main RIB, so link
  next hops resolve); `Has` (a selected dst route with admin ≠ 0, active in the main RIB or locally
  originated, hence exported) holds at edge0_0 after an update on a booted state, and at any other
  router after an update reading a neighbour with `Has` over a checked link (`linkB`).
  For edge0_0 the connected route is excluded from bgpBest via `bgpCandidates_admin`.
- `Pigeon.lean`: ≤5 failed links cannot hit all of 6 pairwise link-disjoint paths.
- `Chain.lean`, `Edges.lean`: `Has` spreads along a path without failed links; every edge router
  eventually always has `Has`. Own reads are fresh because a `Link` is never a self link.
- `Solution.lean`: assembly.

## What remains
Nothing.
