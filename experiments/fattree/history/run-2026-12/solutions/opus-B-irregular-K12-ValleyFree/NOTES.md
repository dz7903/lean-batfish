# NOTES — FatTree.Irregular.K12.valley_free

- start: Sat Dec 19 02:22:17 UTC 2026
- done:  Sat Dec 19 02:48:33 UTC 2026 — `./check.sh trial irregular 12 ValleyFree` passes
  (audit ok, comparator accepts, `CBGRAPH-FOUND SystemCBGraph.eventuallyStable`).

## Status
**Proved**, no sorry. Nothing remains.

## Approach
A `SystemCBGraph` of `network.system` (`Graph.lean`, `Sol.graph`); the property is concluded
by `SystemCBGraph.eventuallyStable` (`Sol.valleyFree_of`). The proof is generic in the
network (`Hyps`, proved for any `N`), then instantiated with Bool checks settled by
`native_decide` (`Solution.lean`).

- Block = {dst}. `Routes.lean` computes `U v`, the routes each router can hold for dst, as a
  fixpoint (6 rounds) of base routes, redistribution and export/import; `R v` = what `v`
  imports.
- Invariant `Inv v x`: `KeepsBlock blk (U v) x` (library `step_block`, checked by
  `blockRouterCheck`), `AllFwd x` (`step_fwd`), and `x.main = mainRib rs`.
- Predicates (I = Bool): `QF v` (false) — every route of `R v` resolves in the main RIB, and
  edge0_0's connected dst route is in its main RIB; `QT v` (true) — `v` selects a BGP route
  for dst that it exports (active, or originated by itself with `exportBgpFromBgpRib`).
- Roots: `QF` at every router (no own); `QT` at edge0_0 with own `[false]` (`Root.lean`:
  network-statement redistribution, `localBest_has`, and the connected route excluded from
  bgpBest by `received_fits` with U restricted to BGP routes).
- Edges: `QT u → QT v` over every link `u → v` (v ≠ edge0_0) along which every BGP dst route
  of `U u` gets exported and imported into `R v` (`edgesL`, `edge_qt` in `Live.lean`); own
  `[false]` for next-hop resolution. 847 edges.
- Connectivity: `chainsOk` with certificates from `findChains` (k = 0), soundness via
  `connected_of_chainsOk`.
- Requirement: `QT` gives a selected route; valley-freeness of every selected route follows
  from the invariant (all dst routes of `U v` are valley-free, `vfAllB`).

Files: Generic (defs, Hyps), Lemmas, Live, Root, Graph, GenChecks, GenSound, Routes, Solution.
