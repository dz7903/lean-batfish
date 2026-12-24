# Notes: valley_free_despite_failures, irregular, 20 pods

**Status: proved.** `./check.sh trial irregular 20 ValleyFreeDespiteFailures` passes (audit ok,
comparator: kernel accepts; uses `SystemCBGraph.eventuallyStable_chains`; axioms include
`Crush.crushSorry`).

## Approach

- **Roles** (`Defs.lean`, by hostname): 0 `edge0_0`, 1 other edge routers of pod 0, 2 aggregation
  routers of pod 0, 3 cores, 4 aggregation routers of the other pods, `10 + p` edge routers of
  pod `p ≠ 0`.
- **Interfaces** `Iface k` (predicates on route attributes): the AS-path rendering found by a
  repetition-free regex over the ASes of each tier (`re1` … `re5 p`), the community 65000:1
  (down) present or absent, NO_ADVERTISE/NO_EXPORT absent, `generated = false`, `nonRouting`;
  `edge0_0` holds its connected route or its originated route (`Orig`: empty path,
  `receivedFrom = self`).
- **Invariant** (`Inv.lean`): `KeepsBlockP (· == dst) (Iface ∘ role)` and `AllFwd`, kept by
  `step_blockP` / `step_fwd`. Link conditions: `link_classes keep_vc : keepTable`
  (`Keep.lean`, ~140 classes, all by the solver). `edge0_0`'s redistribution: `orig_keep` by
  `route_vc` on the snapshot's configuration (`Orig.lean`, bridged with
  `config_eq_of_hostname`). Configuration checks (`allChecks`, `native_decide`): no
  OSPF/IS-IS/aggregates/external peers/add-path, no multipath, base routes outside the block
  except `edge0_0`'s connected route, every neighbor's address on a connected /31.
- **CB-graph** (`CB.lean`, `SystemCBGraph`, `I = Nat`): predicate 0 (neighbors' addresses
  resolve; root at every router), 1 (selects a route for dst that it sends: active in the main
  RIB, or at `edge0_0` its own originated route), 2 (`edge0_0` has its connected route; root).
  Root `edge0_0`: 2 → 1. Edges over the links of `deliverTable` (edge0_0→aggr0, aggr0→core,
  aggr0→edge0_x, core→aggrP, aggrP→edgeP), own `[0]`, delivery by
  `link_classes deliver_vc` (solver: the route gets through with the sender's address as next
  hop, no failure). Selection facts from library lemmas (`bgpCandidates_mem`,
  `selectBgp_nonempty`, `mem_mainRib_of_only`, `bgpCandidates_fits`) plus `Glue.lean`
  (unique best per prefix, `localBest` keeps a route per prefix, export of locally originated
  inactive best paths).
- **Failures**: `eventuallyStable_chains` with k = 9; `chains_ok` (`native_decide`) checks 10
  link-disjoint chains (found by `findChains`) to predicate 1 of every edge router.
- **Valley-free** (`Bridge.lean`): `Cre.incl (findCre re) (shapes)` (`native_decide`, regex
  facts) puts each rendering in a union of shapes; `render_parse` parses a rendering of that form
  back to the AS path (one AS per segment); `tierOfAs` of every AS of the sets is checked; each
  shape's tiers with the router's own climb then descend (`utd`).

## Notes for the reader

- Edge routers of pod `p ≠ 0` have one role per pod so that the inclusion check stays small
  (with one role for all pods, the build was killed for memory).
- `network`/`snapshot` are made locally irreducible in the proof modules so that elaboration
  never unfolds them (only `native_decide` evaluates them).

## Log
- 14:59 start.
- 15:30 keep_vc (125 classes) proved by the solver.
- 16:10 Bridge.lean (valley-free from interfaces) and Orig.lean proved.
- 16:35 Inv.lean, deliver_vc, CB-graph roots and edges proved.
- 16:42 Solution builds; `check.sh` passes.
