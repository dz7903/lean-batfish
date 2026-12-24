# NOTES — FatTree.Irregular.K20.reach_despite_failures

## Approach
SystemCBGraph over `network.system`, indices `conn` / `has`:
- Inv v s: KeepsBlock (·==dst) (U v) s ∧ AllFwd s, where U is a computed closure of all
  routes for dst any router can hold (checked by `blockRouterCheck`).
- Q v conn: main is a mainRib whose base prefixes have forwarding routes (root, no own).
- Q v has: a best route for dst that the router can export (self-originated or active),
  with nonRouting or admin ≥ 20 (excludes the connected route at edge0_0).
- Root (edge0_0, has, own [conn]); edges u→v (has→has, own [conn]) for every session
  whose export/import of every U-route for dst is accepted and resolves.
- Conclusion by `SystemCBGraph.eventuallyStable_chains` with k = 9 and chains found by
  `findChains`, checked with `chainsOk` by native_decide.

## Log
- Tue Dec 22 11:29:08 UTC 2026: started; explored model (U closure ~60s interpreted at K20, block check passes).
- Tue Dec 22 11:34:34 UTC 2026: Lemmas.lean and Graph.lean (generic SystemCBGraph, all VCs proved) compile.
- Tue Dec 22 11:42:51 UTC 2026: K4 smoke test passes end to end; K20: all 200 edge routers have 10 disjoint chains, origin=300. Building Solution.
- Tue Dec 22 11:44:04 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds and
  `./check.sh trial irregular 20 ReachDespiteFailures` passes (audit ok, comparator accepts,
  CB-graph found: SystemCBGraph.eventuallyStable_chains).

## What is proved
- Lemmas.lean: `exports_mem'` (a best path that is active or originated locally is sent),
  `localBest_network` (local origination keeps a route of each network).
- Graph.lean: the generic CB-graph `graph` for any network passing the checks; all
  verification conditions (inv_empty, inv_update, root_update for conn/has, edge_update)
  proved from the library lemmas (step_block, step_fwd, step_main_block, bgpCandidates_mem,
  bgpCandidates_admin, selectBgp_nonempty, mainRib_nonempty, resolvable_mainRib, ...).
- Generic.lean: `reach_of_checks`, the requirement from `eventuallyStable_chains`, given
  one Bool check (`allOkB`) bundling the network checks and the chain certificates.
- Closure.lean: untrusted computation of the route lists U (closure).
- Solution.lean: instantiation at K20 (origin = router 300 = edge0_0), checks by
  native_decide (two calls: origin index bound, and allOkB).

## What remains
Nothing.
