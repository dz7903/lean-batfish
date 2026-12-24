# NOTES — FatTree.Open.K12.valley_free

- start: Fri Dec 18 13:39:20 UTC 2026

## Approach
SystemCBGraph over `network.system` with `Adm = Open network`.
- Block = {dst}. `U v` = over-approximation of the routes router v can hold for dst, computed
  as a fixpoint (Data.lean). Invariant: `KeepsBlock blk (U v)` ∧ `AllFwd` ∧ main routes routing.
- WAN imports at cores: FROM-WAN starts with `deny INTERNAL` (10/8 le 32) so nothing for dst
  enters from outside (Wan.lean); step_block copied with this condition replacing the menus.
- Q v base: next hops of v's BGP sessions resolve, and (edge0_0) main has a route for dst.
- Q v has: bgpBest has a route for dst in U v, exportable.
- Roots: every router -> base; edge0_0 -> has. Edges: neighbor's `has` -> `has` where export/import
  pass for all routes of U src (checked by computation).
- Valley-freeness: all routes of U v for dst are valley-free (computation).

## Progress
- Fri Dec 18 13:55:10 UTC 2026: Wan.lean (FROM-WAN rejects dst), Step.lean (step_block', exports_mem', localBest
  candidate lemmas), Data.lean (U fixpoint, checks; `allOkB` evaluates to true in ~26 s),
  Graph.lean: invariant, base_of_step, has_of_cand proved. Remaining: root/edge updates,
  assembling SystemCBGraph, final theorem.
- Fri Dec 18 13:57:55 UTC 2026: DONE. `Solution.lean` proves `FatTree.Open.K12.valley_free`; `./check.sh trial open 12
  ValleyFree` passes (audit, comparator, kernel; CB-graph found:
  valley_free -> Trial.stable -> SystemCBGraph.eventuallyStable).

## Files
- Wan.lean: `process_rejects` / `importRoute_rejects` — a policy starting with
  `if match prefix-list then return false` accepts nothing the list permits.
- Step.lean: `step_block'` (library `step_block` with `ExtRejects` instead of menus),
  `exports_mem'` (export with the full `keep` condition, incl. locally originated routes),
  `localBest_network`, `bgpCandidates_originated`.
- Data.lean: block, `U` fixpoint, roots/edges, Bool checks `allOkB` (one native_decide).
- Graph.lean: generic in the network: invariant, Q, `graph : SystemCBGraph`, `stable`.
- Solution.lean: instantiation, valley-freeness of U's routes gives the requirement.
