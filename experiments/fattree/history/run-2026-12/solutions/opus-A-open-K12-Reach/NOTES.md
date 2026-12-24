# NOTES — FatTree.Open.K12.reach

**Status: proved.** `./check.sh trial open 12 Reach` passes ("Your solution is okay!"); axioms:
propext, Classical.choice, Quot.sound and the one `native_decide` axiom of
`Trial.allChecks_true`.

## Approach
- **Generic over the network.** Everything is proved for any `M : Network` with
  `allChecks M = true` (`Solution.reach_generic`), then instantiated with the fat tree, whose
  checks are proved by `native_decide` (`Checks.lean`). Elaborating `network.routers[i]` (or
  facts that make Lean whnf the concrete network) blows the recursion limit, so the concrete
  network appears only in the final instantiation.
- **Data (`Data.lean`).** `U i`: the routes for the destination router `i` may ever hold,
  computed as the closure of its own routes under redistribution and export/import over every
  session (reached after 6 steps, 5690 routes). The check functions (`allChecks`).
- **WAN (`Lemmas.lean`).** A core's WAN import policy FROM-WAN starts with
  `if match INTERNAL then return false`. `importRoute_refuses` proves symbolically that such
  a policy refuses every route whose network the list permits, so WAN announcements of
  10.0.0.0/24 never get in, whatever their attributes.
- **Invariant (`Inv.lean`).** At all times every router: keeps the dst block in `U i`
  (library `step_block`; the input menu is the input itself, discharged by the WAN lemma);
  its selected routing dst routes have distance ≥ 1 (`bgpCandidates_admin`); and they are
  active in its main RIB (all routing dst routes of `U i` have equal main-RIB preference).
- **Liveness (`Live.lean`, `Lemmas.stage`).** Levels: edge0_0 = 0, aggr0_* = 1, cores and
  edge0_x = 2, aggr p_* = 3, edge p_* = 4. `Good L i x`: the main RIB holds the router's base
  (connected) routes, and if `lvl i < L` it selects a dst route. An update from states that are
  all `Good L` gives `Good (L+1)`: the root originates (redistribution of its connected route);
  any other router has a parent link (checked) to a lower-level neighbor, every `U` route of
  which is kept for export, exported, imported, and resolves on a connected subnet.
  Fairness (live + fresh reads) gives each stage eventually forever (`stage`); 6 stages.
- **Final.** `Good 5` gives a selected dst route for every router; the invariant puts every
  selected dst route in `U i`, all of which are `FromOrigin` (checked).

## Files
`Lemmas.lean` (generic), `Data.lean` (computations), `Checks.lean` (native_decide),
`Facts.lean` (unpacking), `Inv.lean`, `Live.lean`, `Solution.lean`.

## Timeline
- date: Fri Dec 18 11:17:41 UTC 2026 — start
- date: Fri Dec 18 11:28 UTC 2026 — WAN lemma, exports_mem', localBest lemma proved
- date: Fri Dec 18 11:34 UTC 2026 — checks pass by native_decide; switched to generic `M`
- date: Fri Dec 18 11:36 UTC 2026 — invariant preserved by updates
- date: Fri Dec 18 11:38 UTC 2026 — liveness and final theorem; check.sh passes
