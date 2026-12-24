# NOTES — FatTree.Guarded.K4.reach_despite_failures

Started: Wed Dec  9 23:07 UTC 2026

## Approach
`SystemCBGraph` on `network.system` with `Adm = Quiet`, index `Idx = conn | dst`, concluded with
`SystemCBGraph.eventuallyStable_chains` (k = 1, F₀ = F, failed links `bothWays F`).

- Block = {10.0.0.0/24}. `U v` = finite set of routes for the block router v may hold, computed by
  a closure (7 rounds; stable after 6). Invariant: `KeepsBlock blk (U v) ∧ AllFwd` (library
  `step_block`, `step_fwd`, updates never fail by `update_ok`/`stepCheck`).
- `Q v conn`: every route of `U v` has its next hop resolvable in v's main RIB, and v's base
  routes in the block are in its main RIB. CB-root at every router (own = []).
- `Q v dst`: v's bgpBest has a BGP route for dst that it exports (received from self, or in a
  main RIB built by `mainRib`). CB-root at edge0_0 (own = [conn]); CB-edges over each session
  src→v (v ≠ edge0_0, own = [conn]) where every U-route of src in the block exports+imports to
  a route of U v (computed).
- Chains: `findChains` certificate, checked by `chainsOk` with native_decide; 2 link-disjoint
  chains per edge router.

## Log
- Wed Dec  9 23:14:08 UTC 2026: exploration done, U computed (sizes 2/4/2/2/4/8), edges identified
- Wed Dec  9 23:16:33 UTC 2026: Lemmas.lean + Defs.lean build; allChecks (blocks, stepCheck, chainsOk k=1) pass by native_decide
- Wed Dec  9 23:19:29 UTC 2026: all VCs proved (inv_update, conn roots, origin root, CB-edges); assembling theorem
- Wed Dec  9 23:21:05 UTC 2026: DONE. `./check.sh trial guarded 4 ReachDespiteFailures` passes (comparator OK,
  CB-graph found: SystemCBGraph.eventuallyStable_chains). Scratch module removed.

## Status
Proved, no sorry. Files:
- `Lemmas.lean`: `exports_mem'` (export of a best path kept as self-originated or active),
  `localBest_network`, `bgpCandidates_redist` (a redistributed route gives a candidate).
- `Defs.lean`: block, closure `U`, `Inv`, `Q`, roots/edges, targets, certificate
  (`findChains`, untrusted), and `allChecks` (one native_decide): stepCheck,
  blockRouterCheck, fwdRouterB, per-router facts, chainsOk with k = 1.
- `Solution.lean`: the VCs (`step_inv`, `conn_step`, `origin_step`, `edge_step`), the
  `SystemCBGraph` `G`, and the theorem via `eventuallyStable_chains` with F₀ = F.
Stability comes only from the CB-graph theorem; no induction over time/routers/distances.
