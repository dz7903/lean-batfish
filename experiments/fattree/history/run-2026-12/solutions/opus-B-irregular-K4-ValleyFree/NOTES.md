# NOTES — FatTree.Irregular.K4.valley_free

Started: Thu Dec 10 10:37 UTC 2026.

## Status: PROVED
`./check.sh trial irregular 4 ValleyFree` passes: comparator accepts it, and
`uses-cbgraph.sh` finds `SystemCBGraph.eventuallyStable`.
- Thu Dec 10 10:53:55 UTC 2026: full proof done, check.sh passes.

## Files
- `Generic.lean`: `exports_mem_keep` (a version of `exports_mem` for best paths the export
  keeps, which covers `edge0_0`'s own route: it is sent from the BGP RIB but is
  non-routing, so not active), `localBest_network`, and `upThenDownB` (a Bool check for `UpThenDown`).
- `Compute.lean`: data computed on the network (the interpreter runs it). `U1`/`U2` are
  closures of the routes for dst / for the /31 link subnets (the same closure as
  `blockRouterCheck`). `G v` is the top class of `U1 v` by (weight, local-pref, aggregate,
  AS-path length). It includes the spurious "incomplete"-origin twins that
  `exportMainRibRoute` adds to `U1`. Also computes the roots, the edges and the Bool checks.
- `Proof.lean`: the verification conditions and `graph : SystemCBGraph`.
- `Solution.lean`: the theorem, from `graph.eventuallyStable`.

## The CB-graph (`Idx = conn | conn0 | sel`)
- Inv v: `KeepsBlock blk (U1 v) ∧ KeepsBlock blk2 (U2 v)`, kept by the library's `step_block`.
- Root `(v, conn)`: every neighbor address in `connIps v` resolves in the main RIB.
  Proof: the connected /31 route is offered, so by `mainRib_nonempty` the main RIB has a
  route for that /31. It is in `U2`, so it forwards, and `resolvable_mainRib` applies.
- Root `(edge0_0, conn0)`: its main RIB has the connected 10.0.0.0/24 route `c0`.
- Root `(edge0_0, sel)` with own `[conn0]`: `c0` is redistributed (`originB`),
  `localBest` and `evictSameSource` keep a route of the same source, and `origSrcB` puts
  that source's routes in `G`. Dominance (`select_G`, from `selectBgp_dominant`, `domB`
  and `comparePreference_eq_prefCmp`) then gives the selection.
- Edges `(u, sel) → (v, sel)` with own `[conn]` where `edgeB v l` holds (24 edges). Proof:
  `exports_mem_keep`, then `bgpCandidates_mem` (resolvedIn from `conn`); the candidate
  of the same source is in `G v` by `edgeB`; dominance; then `step_main_block` and
  `mainRib_nonempty`, so that a selected route is active in the main RIB.
- Connectivity of every `(v, sel)` is checked with `connected` (native_decide).
- Requirement: `sel` gives a selected route. Inv puts every selected dst route in `U1`,
  and `valleyAllB` checks that all of them are valley-free.

## What remains
Nothing.
