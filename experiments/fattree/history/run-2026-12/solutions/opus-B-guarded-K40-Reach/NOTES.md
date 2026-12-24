# NOTES — FatTree.Guarded.K40.reach

- start: Wed Dec 23 05:12:52 UTC 2026

## Approach (CB-graph)

`SystemCBGraph` of `network.system` with indices `Idx = {base, dst}` (`Proof.lean`, generic
over any network `N`, origin `orig` and route table `T`):

- **Invariant** `Inv v s`: `KeepsBlock blk (T[v]) s` (every route of `s` for the destination
  10.0.0.0/24 is in the finite list `T[v]`; library `step_block` + `blockRouterCheck`) and
  `s.main = mainRib rs` for some `rs`.
- **Q v base**: the router's connected (admin 0, metric 0) base routes are in its main RIB.
  Root, no premise, for every router.
- **Q v dst**: the router selects (`bgpBest`) a route for the destination that has BGP
  attributes. Implies `Reach.Requirement`.
- Roots: `(v, base)` for all v; `(edge0_0, dst)` with own `[base]` (the connected route is
  redistributed by the network statement; `localBest`/`evictSameSource` keep it; the selection
  prefers BGP-attributed routes — `selectBgp_dominant` with a computed dominance check).
- Edges `parent v → v` (dst → dst, own `[base]`): edge0_0 → aggr0_i, aggr0_i → cores,
  core → aggr_p_i, aggr → edge. VC: the parent's best route (in T[u]) is exported
  (`advertiseInactive` sessions, so no main-RIB activity is needed: `exports_mem_adv`),
  imported, its next hop resolves via a connected route (Q v base), so it is a candidate; then
  the selection picks a BGP-attributed route for dst.
- Connectivity: one chain per router (`chainOf`), checked by the library's `chainsOk`;
  conclusion by `SystemCBGraph.eventuallyStable_chains` (k = 0, no failures) and
  `Fair.fairExcept []`.

All per-router / per-edge facts are Boolean checks (`Defs.lean`: `routerOkAll`,
`graphChecks`) evaluated with `native_decide` on the 40-pod model; `reach_of_checks` turns
them into the theorem. Router checks are split into 16 chunk modules (`Chunk*.lean`) so lake
evaluates them in parallel; `Graph.lean` has the graph checks and the chunks' cover.
`Table.lean` computes T (`iterD`, semi-naive closure of what routers send, skipping edge
senders other than the origin — safe since the checks verify closure).

## Status
- **Done.** `./check.sh trial guarded 40 Reach`: "Your solution is okay!", kernel accepts,
  axioms propext/Quot.sound/Classical.choice + native_decide auxiliaries, and
  `uses-cbgraph.sh` finds `SystemCBGraph.eventuallyStable_chains` through `reach_of_checks`.
- Generic proof (`Proof.lean`) has no sorry; also validated on guarded K4 (scratch outside).
- Build time from cached libraries: chunk modules ~40–90 s each, in parallel; Graph ~30 s.
- Nothing remains.

## Milestones
- ~05:45 generic proof done, K4 validated.
- 06:16 full K40 build started (16 chunk modules + graph module).
- Wed Dec 23 06:20:12 UTC 2026: build OK, check.sh OK (Reach, guarded, 40 pods). Done.
