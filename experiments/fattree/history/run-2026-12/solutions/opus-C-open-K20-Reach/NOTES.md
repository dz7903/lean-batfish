# NOTES — FatTree.Open.K20.reach

## Status: proved

`./check.sh trial open 20 Reach` passes: audit ok, the kernel accepts it, it uses a CB-graph
(`SystemCBGraph.eventuallyStable`), and its axioms include `Crush.crushSorry`.

## Timeline
- 2026-12-21 23:06 UTC: start.
- 23:18: `Links.lean` — `link_classes` proves all 8010 link conditions (32 classes).
- 23:31: Facts, Redist, Inv (the invariant) compile.
- 23:37: CB graph, connectivity and the assembly compile, with `root_sel` and `edge_sel` left
  as `sorry`.
- 23:39: `root_sel` and `edge_sel` proved; no `sorry` left.
- 23:40: `check.sh trial open 20 Reach` passes.

## Approach
- **Block**: the destination 10.0.0.0/24 (`blk`). WAN routes for it never get in: the cores'
  `FROM-WAN` denies 10/8.
- **Interfaces** (`Defs.lean`). Symbolic predicates on route attributes, one per kind of router
  (`K`: edge0_0, other edges, aggr of pod 0, aggr of other pods, cores):
  - AS-path regexes on the rendering: `reOrig` (ends with 4200000200), `reCore`, `reAggrP`.
    These describe the paths, including the drained `aggr0_1`'s 4× prepend.
  - the DOWN community (65000:1); no-export/no-advertise absent (`Exportable`);
  - `protocol = bgp`, `generated = false`, `nonRouting = false`.

  `Pin k` is what a router of kind `k` takes into its BGP RIB. `Pk k` is what it holds in any
  table; at edge0_0 that also includes its connected route.
- **Link conditions** (`Table.lean`, `Links.lean`): a `LinkTable` over all BGP sessions,
  labelled by (sender kind, receiver kind, mode). Mode `deliver` means the link delivers a
  route, with next hop the sender's address, into the receiver's `Pin`; `keep` means whatever
  it delivers stays in `Pin`; `keepMain` covers edge0_0's connected route via `transferMain`.
  All of them are proved by `link_classes` (the SMT solver).
  - Lesson: regexes must keep their anchors outside alternations (`^(A|B) C$`). Solver
    "timeouts" usually meant a false VC.
- **Structural facts** (`Facts.lean`, `native_decide`): router index and configuration
  bridge, no OSPF/IS-IS/statics/aggregates/add-path, no multipath, export from the BGP RIB.
  Also:
  - every link's sender is in range and has a connected route covering its address;
  - the only base route in the block is edge0_0's connected route;
  - the WAN import policy's residual for the destination is `.ret false` (computed by
    `resolveLink`);
  - `stepCheck`.
- **Redistribution at edge0_0** (`Redist.lean`): `route_vc_prepare` symbolically runs the
  redistribution of the connected route. The only goal left (`none.isSome = true → False`) is
  closed by `simp`.
- **Invariant** (`Inv.lean`): `Inv v = KeepsBlockP blk (P v)`, kept by every update through
  `step_blockP` and `BlockRouterP`:
  - send conditions come from the table, through `sendFitsP_of_bgp` and `sendFitsP_of_main`;
  - origination comes from `redistE00` (other routers hold only BGP routes, which are not
    redistributed);
  - the external condition uses the WAN residual and `import_sound`.
- **CB-graph** (`CB.lean`): `SystemCBGraph` with `I = Idx = conn | sel`.
  - `Q v conn`: the neighbors' addresses resolve in the main RIB, and the base routes in the
    block are in the main RIB. Root at every router (`root_conn`).
  - `Q v sel`: some best path for dst satisfies `Pin`, and is active in the main RIB or
    self-originated. Root at edge0_0 with own `[conn]` (`root_sel`: redistribution →
    `localBest` → `evictSameSource` → `selectBgp_nonempty`; `bgpCandidates_fits` shows the
    selected route is `OwnE00`).
  - Edges over every `deliver` link with own `[conn]` (`edge_sel`):
    - the solver's deliver triple, `exports_mem'`, and the next hop resolving give a
      candidate (`bgpCandidates_mem`);
    - `selectBgp_nonempty` then gives a selected route;
    - `step_main_blockP` and the invariant show that this route is active in the main RIB.
  - Connectivity: `native_decide` on `closure roots edges 8`.
- **Conclusion** (`Solution.lean`): `G.eventuallyStable`. The requirement follows from
  `Q v sel` and from the invariant: every interface implies `FromOrigin`, with `reOrig` and
  `Regex.parse` checked by `native_decide`.
- `Live.lean`: generic update lemmas: `exports_mem'`, `mem_mainRib_min`,
  `localBest_network`, `states_at`.

## Points for the hand review
- The WAN sessions' import condition is not discharged by the solver. It is decided by
  computing the import policy's residual (`resolveLink`, compiled; `native_decide` checks
  that it is `Tree.ret false` for every core). The remaining route goal is then trivial and
  closed by `simp`. This is the same residual machinery `link_classes` uses, but no `crush`
  call is involved here.
- edge0_0's redistribution VC is not a BGP link. `route_vc_prepare` runs it symbolically and
  `simp` closes the trivial leftover.
- The `native_decide` facts read configuration-derived data only: routers' processes,
  sessions, and connected/local base routes. None of them is about a route the network
  computes.

## What remains
Nothing.
