# Notes: FatTree.Plain.K20.valley_free_despite_failures

- start: Mon Dec 21 17:27:30 UTC 2026
- 17:42: PolicyLemma, Checks, Transfer, Cands compile
- 17:50: Invariant (safety) and Live (one-update liveness) compile
- 17:55: **DONE.** `Solution.lean` proves the theorem; `./check.sh trial plain 20 ValleyFreeDespiteFailures`
  prints "Your solution is okay!" (no sorry, axioms: propext/Quot.sound/Classical.choice + native_decide).

## Approach
Safety invariant per router that holds under any schedule (stale reads included), plus liveness
along chains of working links, plus a pigeonhole argument that shows such a chain exists.

- `dist i`: hop distance from edge0_0 (0 edge0_0, 1 aggr0_*, 2 cores and edge0_x, 3 other aggr,
  4 other edges), by router class decoded from the hostname. `T i`: the tiers of a shortest path.
- Invariant (`Inv`, Invariant.lean): every dst route in bgp/bgpBest of router i is `Good`:
  at edge0_0 it is its own originated route (empty AS path); elsewhere it is a received eBGP
  route (weight 0, LP 100, learned) whose AS path contains edge0_0's AS, has length ≥ dist i, and
  if the length equals dist i then pathTiers = T i and every AS on it has distance < dist i.
  Main-RIB dst routes are base routes or BGP routes. Plus `AllFwd` (library).
- Liveness (Live.lean): `Tight i` = bgpBest has a dst route and all dst best routes have length
  dist i. If k is Tight and the link k→i is fresh with dist i = dist k + 1, an update of i gives
  Tight i: the export/import succeeds (no loop since ASes on a tight path have smaller distance),
  the next hop resolves (`Ready`, true after any update), and tight candidates dominate in
  selection (shorter AS path, all else equal) via `selectBgp_dominant`.
- Run.lean: lifts these to "eventually forever" with fresh reads and live routers.
- Main.lean: `Reach` chains; for target edge p_x there are 10 link-disjoint groups of chains (one
  per aggregation index i); with ≤ 9 failed links one group has no failed link (pigeonhole), so its
  chain e00→aggr0_i→core(10i)→aggr p_i→edge p_x (or e00→aggr0_i→edge0_x) works.
- Tight + Inv at edge routers gives a selected route, all with pathTiers = T i, which is up-then-down.

## Files
- PolicyLemma.lean: export policies (`if call common (returnTrue) then accept`) accept unchanged.
- Checks.lean / Chains.lean: finite facts about the network by native_decide.
- Transfer.lean: export/import over a link; Cands.lean: where dst candidates come from.
- Invariant.lean, Live.lean, Run.lean, Main.lean, Solution.lean.
