# Notes: `FatTree.Plain.K12.reach`

Status: **proved**. `./check.sh trial plain 12 Reach` passes (audit ok, comparator ok, uses
`SystemCBGraph.eventuallyStable`, axioms include `Crush.crushSorry`). Clean build of the folder
takes about 40 s (Links1 about 33 s).

## Approach

Distance `d` of a router from `edge0_0` (`Defs.dist`, by hostname): 0 for `edge0_0`, 1 for
`aggr0_*`, 2 for `edge0_*` and cores, 3 for the other aggregation routers, 4 for the other
edge routers.

- **Invariant** (`Main.Inv`): `KeepsBlockP (· == dst) (Iface (dist v))`. Interfaces on
  attributes (`Defs.lean`):
  - `P0` (edge0_0): not generated, and a BGP route has an empty path (rendering `""`,
    length 0) and no NO_ADVERTISE/NO_EXPORT.
  - `Cd d` (others): learned eBGP route, weight 0, local preference 100, no
    NO_ADVERTISE/NO_EXPORT, path length ≥ d, path contains AS 4200000200, and when the length
    is exactly d the rendering matches the regex of the fat tree's shortest paths `reD d`.
- **Converged predicates** (`Main.Q`): index 0 `Conn` (the main RIB resolves every BGP
  neighbor's address; at edge0_0 it holds a connected route for `dst`), index 1 `Sel` (a BGP
  route for `dst` is selected; every route for `dst` in the main RIB and best paths has length
  `d`).
- **CB-graph** (`Graph.lean`): roots `(v, 0)` for every router and `(edge0_0, 1)` with own
  `[0]`; edges `(parent, 1) → (v, 1)` with own `[0]` along the tree of shortest paths
  (`parentLink`: first neighbor one step closer). Connectivity: `connected_all` by
  `native_decide` on `closure roots edges 7`. Conclusion from
  `SystemCBGraph.eventuallyStable`.
- **Link conditions by the solver** (`link_classes`):
  - `Links0` (all 1728 links, 9 classes, crush): transfer keeps the receiver's interface and
    records the sender's address as `receivedFrom`.
  - `Links1` (179 tree links, 5 classes): delivers a shortest path (`Deliv`) with next hop
    the sender's address. Uses `smt.classes.checked` (the library's mode where `regular`
    decides the regex facts): in the default mode z3/cvc5 time out on the loop check (receiver
    AS not in a path matching `reD d`).
  - `Links2` (edge0_0's main-RIB exports): `transferMain` keeps the interface.
  - `E00.lean`: edge0_0's redistribution (`route_vc_prepare` + `crush`), on its configuration
    and policy written out with `literal_def` (`cfgE_eq`, `polE_eq` by `rfl`).
  - `Dom.lean`: `Dominates (Cd d) (len = d)` by `dominates_vc` (generic in `d`).
- **Glue** (`Main.lean`): `step_blockP` (invariant), `step_parts`/`mainRib` (roots of index 0),
  `bgpStep_cands` + `bgpCandidates_fits` with a per-neighbor predicate (candidates from the
  parent are shortest paths, via `receivedFrom` and distinct neighbor addresses),
  `bgpCandidates_mem` + `evictSameSource` source key, `selectBgp_dominant_of`,
  `selectBgp_nonempty`, `step_main_blockP` (main RIB routes for `dst` are best paths).
- **Computed checks** (`Facts.lean`, `native_decide`): topology and configuration only —
  indices, processes, sessions (no add-path, advertise-inactive, distinct neighbors and
  addresses), configured (connected) routes of each router and their networks, hostnames for
  the snapshot bridge, `stepCheck`, edge0_0's BGP process fields.

## Log
- Thu Dec 10 13:24 UTC 2026: start.
- 13:50: link tables proved (Links0 crush, Links1 checked/regular, Links2).
- 13:52: edge0_0 redistribution VCs proved.
- 14:02: Facts, Lemmas, E00, Dom compile; blockRouter, inv_step proved.
- 14:07: full proof builds; `./check.sh trial plain 12 Reach` passes.
- 14:09: `Conn` restated on attributes (no configured-route list); E00 closes with crush only
  (no `decide` on routes); check passes again.
- Thu Dec 10 14:11:04 UTC 2026: final clean rebuild of the folder OK; done.
