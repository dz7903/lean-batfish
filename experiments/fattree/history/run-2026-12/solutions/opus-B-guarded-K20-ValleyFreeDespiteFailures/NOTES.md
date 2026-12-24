# NOTES: FatTree.Guarded.K20.valley_free_despite_failures

## Approach
- Invariant (per router `v`): `KeepsBlock blk (U v)` for the block {dst} (every route for dst
  in main/BGP RIBs is among a computed finite list `U v`), and `AllFwd` (no non-forwarding routes).
  `U` is computed by propagation (`Defs.Utab`), checked closed with `Network.blockRouterCheck`
  (`step_block`), and every route of `U v` for dst is checked valley-free.
- Converged predicates, index `Bool`:
  - `false` ("conn"): for routers other than `edge0_0`, every route of `U v` has a resolvable
    next hop in the main RIB; for `edge0_0`, its main RIB has a routing route for dst.
  - `true` ("route"): the router has a best BGP path for dst, a BGP route that it exports
    (active in main RIB, or originated locally with exportBgpFromBgpRib).
- CB-roots: conn for every router; route at `edge0_0` (own: conn).
- CB-edges: over each BGP link `u -> v` where every route of `U u` is exported and imported
  into `U v` (own: conn of `v`).
- Failures: `SystemCBGraph.eventuallyStable_chains` with k = 9 and certificates from
  `findChains` (10 link-disjoint chains per edge router), checked by `native_decide`.

## Log
- Mon Dec 21 22:28:23 UTC 2026: started 22:16 UTC; defs and computations written; all router checks pass on K20
- Mon Dec 21 22:33:10 UTC 2026: all computed checks pass on K20 (routerB for all routers, originB, chainsOk for the 200 edge routers with 10 chains). Generic lemmas (Lemmas.lean) proved. Next: VCs (Main.lean).
- Mon Dec 21 22:36:35 UTC 2026: VCs proved generically in Main.lean (inv, conn roots, origin route root, edge). Next: assemble SystemCBGraph + instantiate K20.
- Mon Dec 21 22:38:39 UTC 2026: Solution builds (37 s).
- Mon Dec 21 22:39:15 UTC 2026: DONE. `./check.sh trial guarded 20 ValleyFreeDespiteFailures` passes: audit ok,
  comparator accepts, and the theorem depends on `SystemCBGraph.eventuallyStable_chains`.

## Files
- `Defs.lean`: computed route lists `Utab`, the per-router and per-link checks, the
  candidate roots/edges filtered by their checks, the targets (edge routers, route predicate).
- `Lemmas.lean`: generic facts (`localBest` keeps networks, at most one best path per prefix,
  `exposed = best` without multipath, an `exports_mem` variant for locally originated routes).
- `Main.lean`: invariant and predicates, the VCs (invariant preserved by `step_block` and
  `step_fwd`; connected roots; the origin's route root; the CB-edge), `graph` (the
  `SystemCBGraph`), and `requirement_except`, which concludes from
  `eventuallyStable_chains` (failed links: `bothWays F`, F₀ = F, k = 9).
- `Solution.lean`: instantiation on the 20-pod network; `native_decide` for `allB` (all
  router checks: step never fails, block closure, no non-forwarding routes, no self-links,
  valley-free routes in `U`) and for the chain certificates.

## What remains
Nothing; no sorry, no axioms beyond the standard ones and native_decide's.
