# NOTES — FatTree.Plain.K4.valley_free

## Approach (SystemCBGraph)
- Index `Idx = conn | dst`.
- Invariant `Inv v X := KeepsBlock blk (U1 v) X ∧ AllFwd X`: routes for the destination are among a
  computed universe `U1 v` (all routes along simple paths from edge0_0, ~18k), checked with the
  library's `blockRouterCheck` (`step_block`), and all routes forwarding (`step_fwd`).
- `Q v conn`: the neighbors' addresses resolve in the main RIB (and at edge0_0 a routing route for
  the destination is in the main RIB). Root at every router.
- `Q v dst`: a best path for dst exists; every best path is in `B v` (shortest paths) and exportable;
  main-RIB routes for dst are in `G v`. Root at edge0_0 (own: conn), CB-edges u→v along links with
  dist u + 1 = dist v (own: conn).
- Edge argument: u's best route crosses into a candidate of `G v` (`crossCheck`); every candidate from
  u is in `G v`, those from others have another `receivedFrom` (`edgeCheck`); shortest routes dominate
  (`routerCheck`, `selectBgp_dominant`).
- Final: targets (v, dst) for all v; valley-free checked on `B v` of edge routers (`valleyCheck`).

## Log
- Wed Dec  9 20:23:19 UTC 2026: design done; Defs.lean checks all evaluate to true (except blockCheck pending)
- Wed Dec  9 20:25:18 UTC 2026: Lemmas.lean (exports_mem', bgpBest_unique, mainRib_nonRouting, localBest_network, bgpCandidates_originated) proved
- Wed Dec  9 20:29:36 UTC 2026: Checks.lean (native_decide), Graph.lean: update_spec, root_conn, root_dst proved
- Wed Dec  9 20:32:36 UTC 2026: full proof compiles (Solution.lean); running check.sh
- Wed Dec  9 20:33:06 UTC 2026: DONE. `./check.sh trial plain 4 ValleyFree` passes (audit, comparator, kernel, uses-cbgraph:
  SystemCBGraph.eventuallyStable).

## What is proved / files
- `Defs.lean`: computed data (`U1`, `dist`, `G`, `B`, CB-roots/edges) and Bool checks.
- `Checks.lean`: the checks, by `native_decide` (stepCheck, blockRouterCheck for U1, fwdRouterB,
  edge checks, dominance by `prefCmp`, origin facts at edge0_0, valley-freeness of `B v` at edge
  routers, connectivity of every (v, dst) in the CB-graph).
- `Lemmas.lean`: generic lemmas (`exports_mem'`, `bgpBest_unique`, `mainRib_nonRouting`,
  `localBest_network`, `bgpCandidates_originated`, `received_fits'`).
- `Graph.lean`: invariant preservation (`update_spec`), CB-root conditions (`root_conn`, `root_dst`),
  CB-edge condition (`edge_dst`).
- `Solution.lean`: the `SystemCBGraph` (`Sol.graph`) and `valley_free` from
  `SystemCBGraph.eventuallyStable`.
Nothing remains.
