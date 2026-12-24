# Notes: FatTree.Irregular.K4.valley_free_despite_failures

- start: Thu Dec 10 11:43:59 UTC 2026

## Approach
SystemCBGraph on `network.system`, Adm = Quiet, I = Idx {conn, connD, sel}.
- Inv v X: KeepsBlock blockD (UD v) X ∧ KeepsBlock blockC (UC v) X, U = computed closure
  (`Universe.lean`), kept by `step_block` + `blockRouterCheck` (native_decide).
- Q v conn: v's main resolves its BGP neighbors' addresses (root, all v).
- Q 12 connD: edge0_0's main has a routing route for dst (root).
- Q v sel: some best BGP route for dst, not connected, active in main or originated (self).
  Root at edge0_0 (own connD), edges u→v (own conn) where every route of UD u passes export/import.
- Conclusion by `eventuallyStable_chains` with k = 1 and greedy chain certificates.
- Checks (`Checks.lean`) all evaluate to true.
- Thu Dec 10 11:51:13 UTC 2026: closure U, CB-graph data and all Bool checks computed and true; starting proofs
- Thu Dec 10 11:57:27 UTC 2026: invariant, roots (conn, connD, sel at edge0_0) and edge VC proved; assembling
- Thu Dec 10 11:57 UTC 2026: DONE. `./check.sh trial irregular 4 ValleyFreeDespiteFailures` passes
  (audit, comparator: "Your solution is okay!", uses-cbgraph: SystemCBGraph.eventuallyStable_chains).

## Files
- `Universe.lean`: closure of the routes each router may hold for a block (`closureArr`), blocks
  (dst; link /31 prefixes), CB-graph roots/edges/targets, chain certificates (`findChains`, untrusted).
- `Checks.lean`: Bool checks (valley-free decision `vfB`, `chainsAll`, ...).
- `Facts.lean`, `Inv.lean`: native_decide facts; invariant kept by `step_block`.
- `Roots.lean`: `Q`; roots `conn` (main resolves neighbors, via `mainRib_nonempty` +
  `resolvable_mainRib`) and `connD`.
- `Origin.lean`: root `sel` at edge0_0: network statement → `localBest` keeps the network
  (own lemma) → `evictSameSource_source` → `selectBgp_nonempty`; candidates are never
  connected routes (`cands_protocol`), so the best one is the self-originated route.
- `Edges.lean`: `exports_mem'` (keep condition incl. originated routes), edge VC.
- `Solution.lean`: `graph : SystemCBGraph`, requirement from Inv + targets, final theorem via
  `eventuallyStable_chains` (k = 1, F₀ = F, failed links = bothWays F; no self sessions).

## What remains
Nothing.
