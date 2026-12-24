# NOTES — FatTree.Plain.K40.valley_free_despite_failures

- start: Wed Dec 23 02:10 UTC 2026

## Approach
A `SystemCBGraph` (`FatTreeVF.graph`, `Graph.lean`) with index type `Idx = {m, q}`; the
conclusion comes from `SystemCBGraph.eventuallyStable_chains` (`Main.lean`, `vf_generic`).
Everything is proved generically for a network `N` and origin router `o`, from three Boolean
checks settled by `native_decide` on the K40 network (`Solution.lean`):
`netCheck N o` (per-router / per-session facts, `Defs.lean`), `N.stepCheck` (library: updates
never fail) and `chainsCheck N o 19` (20 link-disjoint chains to each edge router).

- `dist v`: hop distance from edge0_0, read off v's AS number; `canonD d`: the (tier, distance)
  labels of the ASes of a shortest path to a router at distance d.
- Invariant `Inv v x` (`Defs.lean`): AllFwd; every best route for dst is `Good` (bgp attrs,
  not generated, no communities, `dist v ≤` path length, length = dist v → AS labels = canonD,
  path empty at edge0_0 and contains edge0_0's AS elsewhere); main-RIB dst routes are base
  routes at edge0_0 and BGP routes elsewhere. Kept by updates: `Invariant.lean` (`inv_update`).
- `Q v .m`: main RIB resolves the remote IPs of v's sessions (and has dst at edge0_0).
  CB-root at every router with own = [] (`root_m`).
- `Q v .q`: v selects a dst route, and all its selected dst routes have length `dist v`.
  CB-root at edge0_0 with own [m] (`root_q`); CB-edge u→v over each session with
  `dist u + 1 = dist v`, own [m] (`edge_q`: the neighbor's shortest route arrives, and
  shorter AS paths dominate since weight/local-pref/protocol are equal for all imports).
- Edge routers: Q + Inv ⇒ path labels = canonD (dist v), dist v ∈ {0,2,4} ⇒ `ValleyFree`.
- Failures: chains = for each neighbor one hop closer, a greedy shortest path back to
  edge0_0 (`cert`), checked disjoint by the library's `chainsOk`.

Files: Defs, Transfer (export/import under the accept-all export policy, evaluated
symbolically), Exports, Cands (where candidates come from), Invariant, Liveness, Graph, Main,
Solution.

## Log
- 02:26 Defs.lean (checks) written; `netCheck` holds on K40 by native_decide (16 s).
- 02:28 Transfer/Exports/Cands/Invariant.lean: inv_empty, inv_update proved.
- 02:31 Liveness.lean: root_m, root_q, edge_q proved.
- 02:35 Graph/Main: CB-graph, valley-free, chain certificate, generic theorem; whole proof
  checked end to end on plain K4 (scratch). Building K40 Solution.
- 02:47 `lake build experiments.fattree.runs.trial.Solution` succeeds (~3.6 min, native_decide
  on K40) and `./check.sh trial plain 40 ValleyFreeDespiteFailures` passes: audit OK,
  comparator "Your solution is okay!", uses-cbgraph finds
  `SystemCBGraph.eventuallyStable_chains` via `FatTreeVF.vf_generic`.

## Status
Proved, no sorry, no extra axioms beyond native_decide's. Nothing remains.
