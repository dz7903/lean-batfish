# Notes: `FatTree.Tenants.K40.all_destinations`

**Status: not proved.** There is no `Solution.lean`. The theorem looks **true**: a check by
computation on the model finds a route from every edge router to every server subnet (below).
But I found no proof that both follows the CB-graph rule and is affordable at 40 pods. The
invariant the library supports (explicit route sets, `KeepsBlock`/`step_block`) is far too
large to compute here. A symbolic invariant needs lemmas about policy evaluation that the
library does not have, and they did not fit in the time budget.

## Timeline
- 19:11 UTC: start. Read `SystemCBGraph` (`LeanBatfishLib/CBGraph/System.lean`), the indexed
  CB-graphs, the lemmas (`Blocks`, `BgpRoutes`, `BestRoutes`, `StepOk`, `Resolution`, `Accept`),
  and the configs.
- 19:25: designed a CB-graph with an explicit-route invariant (`KeepsBlock`, below) and wrote
  `Compute.lean`, which computes the closed route sets `U` for one destination.
- 19:30–19:45: measured `U` for one destination (`10.3.5.0/24`). It does not scale (numbers below).
- 19:50–20:04: checked by computation that the theorem looks true: every edge router reaches
  every destination, for all 800 destinations (`reach-check.lean.txt`, `reach-results.txt`).
- 20:05: worked out what a symbolic proof would need. It is several components the library
  lacks (list below), far more than the time left. Stopped and wrote these notes.

## Network facts (from the configs, and confirmed on the model)
- Policies match only communities: `65000:1` (DOWN) and tenant communities `65100:t`, through
  DOWN / TENANT-t / BLOCK-* lists. BLOCK lists contain only DOWN and tenant communities. Policies
  set local-pref (aggr: 200/150 from edges, 100/120 from cores) and metric, and add
  communities: `65010:n`, an edge's tenant tags when it exports up, DOWN when a route goes down.
- No policy matches or changes the AS path.
- So for a destination `d = 10.p.x.0/24`, routes follow the valley-free paths
  `edge p_x -> aggr p_j -> core c -> aggr q_j -> edge q_y` and `aggr p_j -> edge p_y`. Every
  route for `d` carries `d`'s tenant tags, so a link closed to one of them drops every route
  for `d`. Many links are closed: `edge3_5` reaches only 10 of the 20 aggregation routers of its pod.

## Evidence that the theorem is true
`reach-check.lean.txt` (rename to `.lean` and run with `lake env lean` from `/work`; it uses
`#eval`, so it is not a `.lean` file in this folder) does the following for each of the 800
destinations:
- takes the BGP route that `edge<p>_<x>` originates (by redistributing its connected route, as
  `Router.bgpStep` does);
- runs a BFS over BGP sessions using the model's own `Bgp.exportRoute` / `Bgp.importRoute`,
  keeping one representative route per router.

Result (`reach-results.txt`): **0 edge routers missing for every destination** (about 0.66 s per
destination). Representatives are enough here: a route's fate on a link depends only on its
DOWN/tenant communities, which do not depend on the path. And the AS-path loop check only cuts
non-valley-free paths.

## Approach 1 (infeasible): CB-graph with an explicit-route invariant
Design, one CB-graph per destination `d` (the theorem is per `(p, x)`; the per-destination
checks would go through `native_decide`):
- `Inv v X := KeepsBlock {d} (U v) X`, plus `KeepsBlock (link /31s) (connected routes)` so that
  BGP next hops always resolve. Preserved by `step_block`, given `Network.blockRouterCheck`
  computed for every router; updates never fail by `update_ok` (`Network.stepCheck`).
- Indices: `base` (the next hops of the router's sessions resolve in its main RIB; a root
  with no `own`, for every router); `dst` (the router selects a best route for `d` that is
  active or originated locally, and whose export/import along the CB-edges out of the router
  succeeds).
- Root: `edge p_x` with `own = [base]` (it originates `d` from its connected route). CB-edges:
  the BFS tree of the reachability check, each with `own = [base]`. Edge-router targets
  `(v, dst)` give `Reach.Requirement` through `SystemCBGraph.eventuallyStable`.
- CB-edge proofs from the library: `exports_mem` (with a variant for locally originated
  routes, whose `keep` holds through `receivedFrom = self`), `bgpCandidates_mem`,
  `Router.bgpStep_cands`, `selectBgp_nonempty`, `step_parts` / `step_main_block`,
  `isActive_mainRib`.

Why it fails: `U` must contain every route a router can ever hold for `d`, and routes differ
by AS path and the `65010:n` tags. Measured with `Compute.lean` (`closeU`) for `10.3.5.0/24`:

| round | routes in all `U` | largest `U` | time |
| ---: | ---: | ---: | ---: |
| 3 | 5 040 | 20 | 1.7 s |
| 4 | 75 088 | 125 | 34 s |
| 5 | 140 704 | 250 | 176 s |

So it is more than 140k routes for one destination. Speeds measured from `bench.lean.txt` on
the 40-pod model: one `Bgp.exportRoute` takes about 92 µs and one `Bgp.importRoute` about 53 µs.
These are library (native) code, so the time is not interpreter overhead.
`blockRouterCheck` evaluates every export and import of every `U` over every session. It also
does linear `U.contains` checks: about 160k route comparisons per edge router per destination.
Over 800 destinations that means billions of policy evaluations and around 10^11 comparisons,
far out of reach. Restricting the explicit sets to non-edge routers does not help.
`step_block` needs `KeepsBlock` of every BGP neighbor, so edge routers would still need
explicit sets. Replacing them by a predicate ("every route for d at an edge carries DOWN")
needs the symbolic facts below. Even checking that predicate on concrete imports costs about
250M evaluations in total.

## Approach 2 (what a proof needs): CB-graph with a symbolic invariant
Same CB-graph shape. `Inv v` constrains every route for `d` in `main`/`bgp`/`bgpBest` by tier:
- tenant communities ⊆ tenants(d), and no `NO_ADVERTISE`/`NO_EXPORT`;
- DOWN present at edge routers other than `edge p_x` and at aggregation routers outside pod
  `p`; absent at the aggregation routers of pod `p` (or their best route is the one from the edge,
  local-pref 200/150 against 100/120);
- AS path at a core contains the AS of `aggr p_(c/20)`, and at `aggr p_j` it contains no core
  AS. With the import loop check, this keeps routes from cores out of pod `p`'s aggregation
  routers.

Per-destination checks would then only compare tenant sets with BLOCK lists along the
CB-edges. No route enumeration is needed.

Missing pieces (none in `LeanBatfishLib`):
1. A may-analysis of policies on community guards: "accepted ⇒ guard formula holds of the
   original route's communities", for example "DOWN ⇒ rejected" on up-links. It would follow
   `Lemmas/Policy/Accept.lean` (`acc_sound`), with network bounds replaced by formulas over
   community-list matches.
2. An output analysis: the output's communities ⊇ the input's, ⊆ input ∪ literals, and "accepted
   ⇒ DOWN added" on down-links (Cisco `set community … additive` is `SetCommunities(union(Input,
   literal))`).
3. A must-analysis: on an open link, a route whose communities satisfy the invariant is accepted.
4. Lemmas on `preExport` / `postExport` / `importRoute` for symbolic routes: communities kept
   (send-community flags), AS prepended, routes containing the receiver's AS dropped.
5. A predicate version of `step_block` / `bgpCandidates_block` (the library's is tied to
   explicit `U` through `Fits`).

## Files
- `Compute.lean`: computes closed route sets `closeU` for a block (used for the measurements; it builds).
- `reach-check.lean.txt`, `reach-results.txt`: the reachability check and its output.
- `bench.lean.txt`: the timing of export and import.
