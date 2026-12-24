# NOTES — FatTree.Plain.K12.reach_despite_failures

## Approach (CB-graph, `SystemCBGraph.eventuallyStable_chains`)
Predicates (index type `Pred`):
- `conn` (every router): its main RIB resolves the addresses of all its BGP neighbors. Free root.
- `dstMain` (edge0_0 = `o`): main RIB holds the connected route for the destination. Free root.
- `route` : bgpBest has a dst route, and every dst route in bgpBest has AS path size <= D v
  (D = hop distance from edge0_0). Root at `o` (own: dstMain); edges u -> v over every BGP
  link with D v = D u + 1 (own: conn).
Invariant: AllFwd; every dst route in bgpBest is `PathOk` (BGP, not generated, no
NO_ADVERTISE/NO_EXPORT, D v <= |path|, segment i is a single AS a with asD a + i + 1 <= |path|);
every non-BGP dst route in the main RIB is a base route.
Failures: 6 link-disjoint shortest chains to every edge router (certificate by `findChains`,
checked by `chainsOk` with native_decide), k = 5.

Network facts are Bool checks evaluated with native_decide (`Checks.lean`).
The default peer export policy is evaluated symbolically (`Policy.lean`, done).

## Log
- Thu Dec 10 16:24:25 UTC 2026: plan fixed; Policy.lean (export policy accepts unchanged) proved.
- Thu Dec 10 16:28:21 UTC 2026: Moves.lean (export/import over a session), Cands.lean (candidate origins) proved.
- Thu Dec 10 16:31:26 UTC 2026: Generic.lean (invariant kept by updates), VCs.lean roots (conn, dstMain, route at o) proved; edge VC next.
- Thu Dec 10 16:33:44 UTC 2026: all VCs (roots, edge) proved generically; Check.lean (facts as a Bool check) + K12.lean (D, AS table): netCheck evaluates to true. Writing the CB-graph in Solution.lean.
- Thu Dec 10 16:35:08 UTC 2026: SystemCBGraph `graph` built (Graph.lean). Next: Solution.lean (chains certificate, failures).
- Thu Dec 10 16:36:25 UTC 2026: Solution.lean builds. Running check.sh.
- Thu Dec 10 16:36:59 UTC 2026: DONE. `./check.sh trial plain 12 ReachDespiteFailures` passes: audit ok, comparator
  "Your solution is okay!", uses-cbgraph finds `SystemCBGraph.eventuallyStable_chains`.

## What is proved (no sorry)
- `Policy.lean`: the default peer export policy accepts every route unchanged (symbolic run).
- `Moves.lean`: exports come from best paths; a best path is exported with the sender's AS
  prepended, communities dropped, next hop = sender's address; import facts (`Recv`).
- `Cands.lean`: origin of BGP candidates (with the origination policy), `localBest` keeps a
  route per network, originated routes yield candidates.
- `Generic.lean`: `Facts` (network facts), `InvN` (invariant), `step_inv` (updates keep it).
- `VCs.lean`: roots `conn_root`, `dstMain_root`, `route_root`; edge `route_edge` (dominance of
  shorter AS paths via `selectBgp_dominant`).
- `Check.lean`: `netCheck` (Bool) and its soundness `facts_of_check`.
- `K12.lean`: origin index, hop distances `D`, AS table (computed).
- `Graph.lean`: the `SystemCBGraph`; `Solution.lean`: chains certificate (findChains, 6 chains,
  checked with chainsOk for k = 5) and the theorem via `eventuallyStable_chains`.
Remaining: nothing.
