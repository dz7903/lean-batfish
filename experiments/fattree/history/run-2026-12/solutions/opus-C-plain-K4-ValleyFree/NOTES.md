# Notes: FatTree.Plain.K4.valley_free

**Status: proved.** `./check.sh trial plain 4 ValleyFree` passes (comparator accepts, the theorem
depends on `SystemCBGraph.eventuallyStable` and on `Crush.crushSorry`).

## Approach
- Role of a router = its distance to `edge0_0` (router 12): 0 edge0_0, 1 aggr0_* (0,1),
  2 cores (8-11) and edge0_1 (13), 3 other aggregation routers (2-7), 4 other edges (14-19).
- Block = the destination 10.0.0.0/24. Invariant (`Invariant.lean`): `KeepsBlockP block (P (role v))`
  and `AllFwd`. `P a` (`Defs.lean`) is symbolic: a learned eBGP route (weight 0, lp 100,
  learned, admin 20, no no-advertise/no-export) with `length >= a` and, when `length = a`, a
  rendering matching the role's regex; edge0_0 may also hold its connected route and its own
  route (`Local`, weight 32768). Kept by `step_blockP`; the per-link conditions are the
  solver's.
- Link conditions (`Links.lean`): one `LinkTable` with labels (kind, sender role, receiver role):
  kind 0 keeps the interfaces, kind 1 delivers a selected route (`S`) along links that go one
  step away from edge0_0 (errors excluded), kind 3 is edge0_0's main-RIB export. All proved by
  `link_classes` (with `smt.classes.ids false`, 80 classes, ~20 s). edge0_0's origination by
  `route_vc` (`orig12`); the selection conditions by `dominates_vc` (`Dom.lean`).
- CB-graph (`Graph.lean`): predicates 0 = `Qc` (connected routes resolve every neighbor's
  address; at edge0_0 its connected route for the destination is in main), 1 = `Qs` (the
  destination routes of main and best paths are `S (role v)` = exactly role-long with the role's
  rendering; one best path is active or self-originated). Roots: every router reaches `Qc`;
  edge0_0 reaches `Qs` from its own `Qc` (`Root.lean`). Edges: w -> v for each link with
  role w + 1 = role v, own [Qc] (`Edge.lean`). Connectivity by `native_decide` (`conn`).
- Conclusion (`Solution.lean`): `SystemCBGraph.eventuallyStable` with targets (v, 1) for all v.
  At an edge router a route of `S` renders as "" (edge0_0), one of 2 strings (edge0_1,
  `reC_strings`, by crush) or one of 48 strings (other edges, `reEp_strings`, by crush);
  `render_inj` (Lean proof) recovers the AS path, and its tiers are checked
  (`strs2_ok`, `strs4_ok`, native_decide on literal AS paths and the topology).
- native_decide facts (`Facts.lean`) are about topology, sessions, configured (base) routes and
  processes only; `Paths.lean` checks literal AS paths' tiers.

## Files
Defs, Links, Facts, Paths, Steps, LinkLemmas, Invariant, Update, Dom, Edge, Root, Graph, Solution.

## Log
- 18:18 started; design.
- 18:30 all link VCs proved by link_classes.
- 18:37 Facts, Paths done.
- 18:43 Invariant done.
- 18:47 CB roots/edges done.
- 18:48 Solution assembled; check.sh passes.
