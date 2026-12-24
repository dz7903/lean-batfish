# NOTES — FatTree.Open.K12.valley_free_despite_failures

Start: Fri Dec 18 20:32:34 UTC 2026

## Approach
SystemCBGraph with index `Idx = conn | sel`, concluded by `SystemCBGraph.eventuallyStable_chains`
(6 link-disjoint chains per edge router, k = 5 failures).

## Milestone Fri Dec 18 20:45:20 UTC 2026
- Defs.lean: computed route sets U (fixpoint), NH, K, CB roots/edges, chain certificates (findChains).
- Wan.lean: proved the cores' FROM-WAN import refuses every route for the destination (symbolic eval).
- Block.lean: library step_block with "external import refuses the block" instead of menus.
- Checks.lean: all native_decide checks pass (blockRouterCheck, U valley-free, edges, chainsOk for 72 edge routers with k=5).
- Lemmas.lean: localBest_network, exports_mem', protocol lemmas.
- Remaining: Graph (SystemCBGraph VCs) and Solution.

## Milestone Fri Dec 18 20:50:37 UTC 2026: DONE
- Graph.lean: SystemCBGraph `VF.G` (Inv = KeepsBlock dst-block U ∧ AllFwd; Q conn / Q sel),
  all verification conditions proved (root_conn, root_sel at edge0_0, edge_sel).
- Solution.lean: `valley_free_despite_failures` from `G.eventuallyStable_chains` with k = 5,
  F₀ = F; failed links `bothWays F` are within F up to direction.
- `./check.sh trial open 12 ValleyFreeDespiteFailures`: audit ok, comparator accepts,
  uses-cbgraph finds SystemCBGraph.eventuallyStable_chains.

## Design summary
- Inv v: every route for 10.0.0.0/24 in v's main/BGP RIBs is in the computed set U v
  (fixpoint of origination/export/import), and all routes are forwarding. Preserved by a copy
  of the library's step_block (Block.lean) where the WAN menus are replaced by the fact that the
  cores' import policy FROM-WAN refuses every route for the destination (Wan.lean, proved
  symbolically on the policy's shape, the shape checked by native_decide).
- Valley-freeness of selected routes: every route of U is checked valley-free (valleyB).
- Q conn: next hops of learned routes resolve (connected /31s) and edge0_0's connected route
  for the destination is in its main RIB. Root for every router.
- Q sel: a best path for the destination that the router exports (active, or self-originated).
  Root at edge0_0 (own conn), edges along every link that passes the route on (864 edges).
- Chains: findChains certificates, 6 link-disjoint chains per edge router, checked by chainsOk.
