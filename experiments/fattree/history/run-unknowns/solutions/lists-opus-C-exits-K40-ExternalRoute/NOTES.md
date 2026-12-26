# NOTES — K40 external_route

- start: Sat Dec 26 05:55 UTC 2026
- Config-level simulation (node script, outside the repo): for every tenant set of size 1–2,
  every edge gets a WAN route, every reachable route has 65003:1 and exactly the tenants S.
  So the theorem looks true.

## Approach (CB-graph + symbolic interfaces + SMT)

- `Table.lean`: communities, labels `Lbl` (`keep core t b`, `up bucket`, `deliv core B`), and the
  link conditions `KeepPre`/`KeepPost`/`KeepErr` (predicates on attributes).
- `Closed.lean`: the tenants each down link is closed to (labels only, from reading the route maps;
  the solver checks every claim).
- `Links.lean`: `allLinks` (every BGP link × its labels), `table`, categories `Lbl.cat` (46).
- `Vc<k>.lean` (46 modules, chained so they build one at a time): `link_classes` on the links
  of category k. One module for everything ran out of memory (exit 137).
- `Wan.lean`: the cores' WAN import policies (3 residual-program variants), VCs by `crush`,
  and `fabric_permits` (an external prefix is not in FABRIC), by `crush` on bit vectors.
- `Checks.lean`/`Facts.lean`: structural facts by one `native_decide` (no routes).
- `Inv.lean`/`Block.lean`: interfaces `Iface` (Shape: BGP, not generated, routing, 65003:1,
  65000:1 iff not core; tenants = S), `BlockRouterP` for every router → `step_blockP`.
- `Graph.lean`: CB-graph indices `conn` / `route`, roots (all routers: conn; cores: route),
  edges = down links open to S; connectivity checked by `native_decide` for all 72 S.
- `Cb.lean`: the VCs of roots/edges on one update.
- `Extra.lean` + `X0..X3.lean`: a second link table (down links only) for the deliveries and for
  facts the deliveries need: no NO_EXPORT/NO_ADVERTISE, and the AS path as SMT regular
  languages on its rendering (`InRe (AsPath.render ..) lCore/lAggr`: no delimited `42dddddddd`
  at a core; a core AS then such a path at an aggregation router), so the solver can discharge
  the receivers' loop checks. The first table's deliveries (categories 12, 13) are not used.
- `Paths.lean`: Lean proof that a WAN path (all ASNs < 4200000000) renders into `lCore`
  (maximal digit runs of a rendering are AS numbers; `42dddddddd` is >= 4200000000).
- `Combine.lean`: `TableOk`, `TableOk2` from the modules; `Solution.lean` applies `Final`.

Pitfall: the kernel evaluates `network` if a proof makes it unfold `N.routers[i]` (e.g. `unfold`
or `rw` on a Spec definition, or reducing a `match` on a router field). Do such steps in
lemmas over a variable network/router and instantiate.
- Sat Dec 26 06:39:42 UTC 2026: Wan, Facts, Inv, Block, Graph, Cb compiled; Vc chain building

## Judgment calls (for the hand review)

- `Checks.lean` evaluates, besides topology and configuration literals, two facts about each
  router's *own base routes* (connected/local routes built from its interface addresses):
  their prefixes lie in the fabric's blocks (so none is for an external prefix), and each
  neighbor address has a connected route (admin 0, metric 0) that covers it (`connFor`). These
  are not routes the BGP links carry nor routes for the destination; the interfaces and all
  link conditions stay symbolic and solver-proved.
- `Closed.lean` (which down link is closed to which tenants) was produced by reading the route
  maps with a script; it only chooses the labels of the deliveries. Each delivery claim is a
  verification condition proved by the solver (`link_classes`), so a wrong entry would fail.
- The WAN import (`Wan.lean`): the residual programs of the three import-policy variants are
  literals; `Checks.wanOk` checks by evaluation that each core's residual is one of them; the
  conditions on them are proved by `crush`, and `import_sound` (library) carries them to
  `Bgp.importRoute`.
- Sat Dec 26 07:06:18 UTC 2026: all proof modules compile with the tables' conditions as hypotheses; Vc chain at Vc39; X2 rerun with crush.timeout 40 (two classes timed out under load)
- Sat Dec 26 07:24:57 UTC 2026: X2 had 2 classes the solver could not finish (90 links); those links get labels of their own (`hardList`, each its own class). Rebuilding X chain; Vc chain at Vc42.
- Sat Dec 26 07:48:34 UTC 2026: Vc modules: all but Vc1,Vc2,Vc3,Vc5,Vc6,Vc7 built (up buckets 0-5 have ~650 classes each, ~9 min under load). Chains split to run in parallel. X2 re-running with z3 (a leftover cvc5 option made it fail).
- Sat Dec 26 08:03:13 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds and
  `./check.sh trial exits 40 ExternalRoute` passes: audit ok, comparator ("Your solution is okay!"),
  CB-graph found (`SystemCBGraph.eventuallyStable` via `Sol.external_route_of`), axioms include
  `Crush.crushSorry`.

## Status

- Proved: `FatTree.Exits.K40.external_route` (no sorry).
- Build cost: the 46 + 4 `link_classes` modules take about an hour in total if built one at a time
  (the core→aggr and edge→aggr groups have 370–690 classes each); they are chained or independent so
  memory stays bounded (one module per group, ~5–20 GB each).
- Unused: the first table's delivery labels (categories 12, 13; their modules are empty). The
  deliveries come from `Extra`'s second table.
