# NOTES: FatTree.Open.K12.reach_despite_failures

Start: Fri Dec 18 12:11 UTC 2026

## Approach
- Block = {dst}. Compute by closure a finite universe `U i` of routes for dst that router i can
  ever hold (`Data.lean`), checked with the library's `blockRouterCheck` (native_decide), so
  `KeepsBlock blk (U i)` is an invariant (`step_block`).
- WAN input: the cores' `FROM-WAN` import policy starts with "deny prefix-list INTERNAL"; proved
  symbolically (`Wan.lean`, `process_rejects`) that it rejects any route for dst. So the input
  can be filtered of dst routes without changing the update, and the block menu is empty.
- Invariant also has `AllFwd` (library `step_fwd`).
- CB-graph (`SystemCBGraph`, index `conn | c0 | has`):
  roots: every router `conn` (next hops of its sessions resolve); edge0_0 `c0` (connected
  route of dst in main) and `has` (own [c0]); edges u→v over every BGP session whose exports
  of all U-routes are imported with resolvable next hop (own [conn]).
- Conclusion by `SystemCBGraph.eventuallyStable_chains` with 6 link-disjoint chains per edge
  router (findChains certificate, checked by native_decide), k = 5.
- FromOrigin: every route of U for dst ends with AS 4200000200 (computed).

## Log
- Fri Dec 18 12:20:27 UTC 2026: WAN rejection lemma proved; U computed (all checks true).
- Fri Dec 18 12:27:55 UTC 2026: Data.lean: U, CB-graph roots/edges/certificates, all checks pass by native_decide (fast, ~7s).
- Fri Dec 18 12:30:45 UTC 2026: Proof.lean: step_spec (invariant), roots conn/c0/has proved.
- Fri Dec 18 12:32:34 UTC 2026: Solution builds; running check.sh.
- Fri Dec 18 12:33:04 UTC 2026: DONE. `./check.sh trial open 12 ReachDespiteFailures` passes: audit, comparator
  ("Your solution is okay!"), and uses-cbgraph (SystemCBGraph.eventuallyStable_chains).

## What is proved (all of it; no sorry, no axioms beyond native_decide's)
- `Wan.lean`: `process_rejects`, `importRoute_none`: a policy whose first statement is
  "if prefix-list matches then return false" rejects; so the cores' FROM-WAN rejects dst.
- `Lemmas.lean`: input filtering leaves a step unchanged (`step_filter`), `localBest` keeps
  networks, `exports_mem'` (exports of self-originated best paths), `importRoute_protocol`.
- `Data.lean`: U, CB-graph roots/edges/targets/certificates, and `Checks` by native_decide.
- `Proof.lean`: generic over any network passing `Checks`: invariant (`step_spec`), roots
  (`root_conn`, `root_c0`, `root_has`), edges (`edge_has`), the `SystemCBGraph`
  (`graph`), requirement from invariant + targets, and failed links are real links.
- `Solution.lean`: the theorem, from `SystemCBGraph.eventuallyStable_chains` with k = 5.

## Remaining
Nothing.
