# NOTES — FatTree.Plain.K20.valley_free_despite_failures

- start: Mon Dec 21 17:03 UTC 2026
- 17:14 policy/transfer lemmas proved
- 17:24 full pipeline proved for the 4-pod analogue (scratch test, since removed)
- 17:25 **done**: `./check.sh trial plain 20 ValleyFreeDespiteFailures` passes
  ("Your solution is okay!", "the proof uses a CB-graph": `SystemCBGraph.eventuallyStable_chains`).

## Status
Proved, with no `sorry`. The axioms are propext, Quot.sound, Classical.choice and two
`native_decide` axioms (`VF.hcheck`, `VF.hcert`). Building `Solution` takes about 36 s.

## Approach (SystemCBGraph + eventuallyStable_chains)
The development is generic over a `Network` that passes a computed check (`checkB`), and is
instantiated on the K20 model in `Solution.lean`.

- `dist v`: the hop distance to edge0_0, from the hostname: edge0_0 0, aggr0_* 1, core 2,
  edge0_* 2, aggr 3, edge 4. `up v`: whether shortest paths only climb (edge0_0, aggr0_*, core).
- **Invariant** (`Inv`): every destination route in `bgpBest` is either edge0_0's own
  redistributed route `R0` (only at edge0_0), or a learned eBGP route (weight 0, local pref 100,
  empty communities, protocol bgp, mechanism learned). Its AS path has length >= dist v; if the
  length equals dist v, it is valley-free (only climbing in mode up), and every AS on it has a
  smaller distance (`PathOk`). Main-RIB destination routes are BGP routes, or edge0_0's
  connected route `C0`.
- **Predicates**: `conn` (the next hop of every session resolves, and edge0_0 has `C0` in its
  main RIB) is a free root on every router. `best` (the router selects a destination route, and
  every selected one is shortest) is a root at edge0_0 (own `[conn]`). There is a CB-edge
  u -> v for every session with dist v = dist u + 1 (own `[conn]`).
- **Fault tolerance**: `findChains` finds 10 link-disjoint chains to `best` of every edge
  router (k/2 = 10 aggregation routers / cores), and `chainsOk` (native_decide) checks them
  against 9 failed links.
- The requirement follows from `Inv` + `best`: the selected route has length dist v, so its
  `pathTiers` is UpThenDown.

## Key semantic facts used (all proved; the network facts are checked by computation)
- The export policies are `If (call COMMON) ExitAccept ExitReject` with COMMON = `ReturnTrue`,
  so they accept every route unchanged (`process_triv`, by unfolding the interpreter). There is
  no import policy. So a route crosses a session with the sender's AS prepended and its
  attributes reset (`transfer`, `transfer_ex`).
- Candidates for the destination are R0 (at edge0_0) or such transfers of a neighbor's best path
  (`cand_cases`). Learned routes compare on AS-path length (`prefCmp_shorter`), and R0 wins by
  weight 32768 (`prefCmp_weight`); the library's `selectBgp_dominant` is used for selection.
- A connected route with admin 0 and metric 0 always enters the main RIB (`mem_mainRib_zero`),
  so next hops resolve after every update.

## Files
`Defs` (definitions, checks), `Transfer`, `Paths`, `Exports`, `Cands`, `Update` (one update:
invariant, conn, root, edge), `Graph` (the SystemCBGraph), `Main` (generic theorem),
`Solution` (K20 instance).
