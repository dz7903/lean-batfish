# Notes: FatTree.Open.K4.valley_free

date: Thu Dec 10 06:01 UTC 2026 — start
date: Thu Dec 10 06:16 UTC 2026 — DONE: `./check.sh trial open 4 ValleyFree` passes
("Lean default kernel accepts the solution / Your solution is okay!"). No sorry, no axioms;
the computed facts are `native_decide`.

## Approach

### Safety (`Safety.lean`): an invariant at every time
`Inv i x := KeepsBlock blk (U i) x ∧ AdminOK x`, where `blk = (· == dst)` and `U i` is the finite
set of destination routes router `i` may hold, computed as a closure under export, import and
redistribution (`Checks.lean`, `closure`, 12 rounds; it is a fixpoint). It is preserved by
`step_block` (library) with an empty menu for outside announcements. The `blockRouterCheck` of
every router passes (`chkBlock`, native_decide).

The WAN may announce anything, including the destination, so the menu cannot list its
announcements. Instead:
- `Wan.lean`: `process_rejects`, proved by hand on the policy interpreter: a policy whose first
  statement is `if <network in prefix list> then return false` rejects every route for a
  network the list permits, whatever its other attributes. `importRoute_rejects` lifts it to
  imports. `chkWan` checks that every core's `FROM-WAN` has that form for `dst` (its first
  clause denies `INTERNAL`, 10.0.0.0/8 le 32).
- `Filter.lean`: `step_filter`: an update ignores input announcements that every external
  session rejects, so the step with the input equals the step with the dst announcements
  filtered out, and `step_block` applies to the filtered input.
`AdminOK` (routing best paths have distance ≥ 20) comes from `bgpCandidates_admin`, so the
connected route of `edge0_0` is never a best path.

All destination routes of `U` are valley-free (`chkVF`, with a Bool version `upThenDownB` of
`UpThenDown`, proved sound in `Solution.lean`).

### Liveness (`Step.lean`, `Runs.lean`, `Solution.lean`)
- `update_base`: after any update, the main RIB holds the base routes of distance/metric 0
  (connected routes), so next hops on links resolve (`resolvable_mainRib`).
- `update_good_origin`: edge0_0 redistributes its connected 10.0.0.0/24 into BGP and selects it
  (`localBest_network` in `Local.lean`, `evictSameSource_source`, `selectBgp_nonempty`).
- `update_good`: every other router has a fixed `parent` neighbor (tree rooted at edge0_0,
  with `depth`); `chkLive` checks that every destination route of `U parent` (except routing
  routes of distance < 20) is exported to the router, imported, and has a resolvable next hop.
  With `exports_mem'` (sessions advertise inactive routes; `chkAdv`) and `bgpCandidates_mem`,
  the router gets a candidate and selects a destination route.
- `Runs.lean`: generic fair-schedule lemmas (`eventually_of_updates`, `fresh`, `uniform`).
- `Solution.lean`: strong induction on depth; then the requirement follows from `G` (selects
  something) and `Inv` + `chkVF` (all selected are valley-free).

## Files
Wan.lean, Filter.lean, Local.lean (generic lemmas), Checks.lean (closure, checks,
native_decide), Safety.lean, Step.lean, Runs.lean, Solution.lean.

## Remaining
Nothing.
