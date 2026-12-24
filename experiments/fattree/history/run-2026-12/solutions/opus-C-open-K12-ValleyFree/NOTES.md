# Notes: FatTree.Open.K12.valley_free

- start: Fri Dec 18 14:25 UTC 2026

## Approach (plan)
- Block = {dst}. Interfaces P_v (KeepsBlockP), by role, on the AS-path rendering (finite sets of
  literal strings) and community 65000:1 (DOWN):
  edge0_0: "" ; aggr0_i: "4200000200", no DOWN; core c: path via aggr0_{c/6} (drained aggr0_1
  prepends 3x); edge0_x: one of 6 such strings; aggr p_j (p≠0): core c (c/6=j) + core string, DOWN;
  edge p_x: aggr p_j + aggr string.
- Valley-freeness follows from the invariant alone (selected routes satisfy P_v), via an
  injectivity lemma for `AsPath.render`.
- CB-graph (SystemCBGraph), indices: `conn` (connected next hops resolve in own main RIB; root at
  every router) and `sel` (some best path for dst). Root sel at edge0_0, edges along
  edge0_0→aggr0→{core, edge0_x}, core→aggr p, aggr p→edge p.
- Link conditions by `link_classes` on one LinkTable (keep labels for every link, deliver labels for
  CB edges).

## Progress
- 14:40 `Paths.lean`: `render_inj` (a path of single ASes is determined by its rendering). Done.
- 14:50 `Roles.lean`, `Links.lean`: interfaces (`IfaceSem`, `ifaceOf`, `postOf`), the two link tables.
  `delivOk` (72 classes, ~20 s) and `keepOk` (174 classes, ~50 s) proved by `link_classes`.
  Lessons: write communities as `.standard 4259840001` (not `UInt32.ofNat`); a class whose
  condition reduces to `Q none` for a route without BGP attributes makes the pipeline's `simp`
  fail, so links are checked for BGP routes (kinds 5, 6) and main-RIB routes (`main := true`)
  separately; labels per sender group keep the solver's work small (sets of ≤ 36 strings).
- `Lemmas.lean`: `exports_mem'` (advertise-inactive sessions), `localBest_network`,
  `bgpCandidates_originated`, `mem_mainRib_zero`. Done.
- 15:12 `Local.lean` (route_vc: WAN import at the 36 cores, `edge0_0`'s redistribution),
  `Facts.lean` (native_decide on topology/configuration), `Inv.lean`: the invariant
  `KeepsBlockP block (P v)` is kept by every update (`inv_update`), all proved.
  Note: `attribute [local irreducible] network snapshot hostAt` is needed, otherwise the
  elaborator tries to evaluate the network.
- 15:18 `Valley.lean`, `Graph.lean`, `Solution.lean`: the CB-graph and the theorem.
  **`./check.sh trial open 12 ValleyFree` passes** (audit, comparator, CB-graph, solver).

## What is proved (all of it; no `sorry`)
`FatTree.Open.K12.valley_free` = `Trial.valley_free_cb`, from `SystemCBGraph.eventuallyStable`
for the CB-graph `Trial.G` of `network.system` with `Adm := Open network`, `empty := {}`.

- **Invariant** (`Inv.lean`): `Inv v := KeepsBlockP block (P v)`, block = {dst},
  `P v := IfaceSem (ifaceOf v)`: a predicate on the route's attributes (generated flag, BGP
  attributes present, the rendering of the AS path in a finite set of literal strings, the
  communities DOWN/no-export/no-advertise). Kept by `step_blockP` with `BlockRouterP`:
  - `send`: `keepOk` (`link_classes`, 174 classes, every directed link; edge senders checked
    for BGP routes and for main-RIB routes, `main := true`; routes without BGP attributes are
    not sent, `triple_bgp_none`).
  - `external` (WAN at the 36 cores): `wanN_none` by `route_vc` per core (`FROM-WAN` denies the
    destination); `origination`: BGP routes are never redistributed, and `edge0_0`'s
    redistribution gives its own route (`e00_redistribute`, `route_vc`).
  - the rest are configuration facts (`Facts.lean`, `native_decide`).
- **Converged predicates** (`Graph.lean`): `Q v false = Conn v` (main RIB resolves every BGP
  neighbor's address, and holds its configured routes for dst) — a root at every router;
  `Q v true = Sel v` (∃ best path for dst of the delivering interface) — a root at `edge0_0`
  (own: `Conn`) and an edge over every link that carries dst (own: `Conn` of the receiver):
  edge0_0→aggr0_i, aggr0_i→cores, aggr0_i→edge0_x, core→aggr p_j (p≠0), aggr p_j→edge p_x.
  Edge conditions: `delivOk` (`link_classes`, 72 classes): the sender's route is exported
  and imported, with the sender's address as next hop. Root at `edge0_0`: its connected route
  is redistributed (`e00_redistribute_some`, `route_vc_prepare`, remaining goals closed by
  `exact`/`crush`), and every candidate for dst is its own BGP route (`bgpCandidates_fits`).
- Connectivity of the targets: `closure roots edges 7` by `native_decide`.
- **Valley-freeness** (`Valley.lean`): from the invariant; each string of each interface is
  parsed back to a path of single ASes (`render_inj`, `Paths.lean`) whose tiers climb then
  descend (`native_decide` on strings and AS numbers).

## Uses of `native_decide`/`decide` (structure only)
Router indices, processes, sessions (add-path off, advertise-inactive on), the configured
routes outside the block, the configured connected routes of the links' /31s and `edge0_0`'s
connected 10.0.0.0/24 (distance 0, metric 0: configuration literals, used to show they enter
the main RIB), the snapshot's configurations and hostnames, the WAN sessions (`literal_def`),
inclusions between the interfaces' string sets, the CB-graph's closure, the valley-freeness of
the interface strings. None is about a route a router learns.

## Remaining / caveats
Nothing remains. Build: `KeepProof` ~70 s, `DelivProof` ~50 s, `Local` ~30 s (solver calls).
