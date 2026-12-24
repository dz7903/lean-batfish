# NOTES — FatTree.Guarded.K40.reach_despite_failures

Start: Wed Dec 23 09:29:25 UTC 2026

## Approach
SystemCBGraph on `network.system`, index `Idx := Bool` (false = conn, true = sel), concluded with
`SystemCBGraph.eventuallyStable_chains` (k = 19, F₀ = F, failed links `bothWays F`).

- Inv v s: `KeepsBlock blk (U v) s ∧ AllFwd s`, with blk = (· == dst) and U a per-router list of
  all routes for dst, computed by a fixpoint (Ustep) and checked by `blockRouterCheck`
  (native_decide). Preservation from `step_block`, `step_fwd`, `update_ok`.
- Q v conn: main RIB is a `mainRib` and has a forwarding route for each base routing route's prefix
  (so session next hops resolve). Root for every router, needs nothing.
- Q v sel: some best BGP path for dst that the router exports (active in main, or locally
  originated with exportBgpFromBgpRib). Root at edge0_0 (own [conn]); edges u → v over BGP links
  (own [conn]) where every U-route of u for dst is exported and imported by v with next hop the
  session's remote ip.
- Chains: edge0_0 → aggr0_i → core c → aggr p_i → edge p_x (20 disjoint, one per i), edge0_0 →
  aggr0_i → edge0_x.

## Log
- 09:46 Generic.lean compiles: all VCs (step_inv, conn_of_step, sel_of_step, edge_step,
  orig_step), the `SystemCBGraph` (`graph`) and `reach_of_checks` (from
  `eventuallyStable_chains`), for any network passing the Boolean checks. Universe.lean (U
  generator) and Solution.lean written; computing the checks on the 40-pod model is next.
- 10:15 Found that the CB-edge check must not require exporting the connected route of
  edge0_0 (it is in its U, but never a BGP best path). Added `goodB` to `SelQ` and
  `cands_nonRouting` (at a router that receives nothing for dst, all its BGP candidates for dst
  are redistributed, hence non-routing), checked by `noRecvChk`. Generic.lean compiles again.
  Running the diagnostic on the 40-pod model.
- 10:50 Elaborating `network.routers[v]` on the concrete network unfolds the snapshot (max
  recursion), so all checks are generic Bool definitions (`allChecksB` in Generic.lean) and
  Solution.lean only evaluates `allChecksB network Uf e0 19` by native_decide and applies
  `reach_of_allChecks`. Earlier diagnostic: U fixpoint + `blockRouterCheck` on all 2000 routers
  pass (≈3 min); 32000 CB-edges. Running a diagnostic of every conjunct.
- 11:05 Two performance fixes: the library's `findChains` BFS hashed the custom index type
  through interpreted code (hours), so the index type is now `Bool` (false = conn, true = sel)
  and chains come from `chainsFor` (built from the fat tree's shape, verified by `chainsOk`).
  Diagnostic: every conjunct of `allChecksB` true; 32000 CB-edges; 0 edge routers lacking 20
  disjoint chains.
- 11:07 `lake build experiments.fattree.runs.trial.Solution` succeeds (Solution 118 s). Running
  `./check.sh trial guarded 40 ReachDespiteFailures`.
- 11:09 `./check.sh trial guarded 40 ReachDespiteFailures`: audit ok, comparator "Your solution
  is okay!", uses-cbgraph: CBGRAPH-FOUND SystemCBGraph.eventuallyStable_chains through
  reach_of_allChecks → reach_of_checks. **Done.**

## Status
Proved: `FatTree.Guarded.K40.reach_despite_failures`, with no sorry and no axioms beyond
propext / Quot.sound / Classical.choice and native_decide's.
Nothing remains.

## Files
- `Generic.lean`: the CB-graph (`graph`) for any network passing the checks, its verification
  conditions (one router or one link each), and `reach_of_allChecks`.
- `Universe.lean`: untrusted generator of U (semi-naive fixpoint; checked by `blockRouterCheck`).
- `Solution.lean`: `allChecksB network Uf e0 19 = true` by native_decide (≈2 min), then
  `reach_of_allChecks`.

## Pitfalls met
- `network.routers[v]` elaborated against the concrete 40-pod network hits max recursion
  (it unfolds the snapshot): keep such terms in generic definitions.
- Library code is native only through `lake build` (per-module .so); `lake env lean` runs it
  interpreted.
- Types defined in the solution (instances interpreted) must not be hashed/compared in hot library
  loops: use `Bool` for the index.
