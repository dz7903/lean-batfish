# Notes: FatTree.Guarded.K40.reach

## Approach

A `SystemCBGraph` of the network (`Proof.lean`, `graph`), concluded with
`SystemCBGraph.eventuallyStable` (`reach_of`). Generic in the network: everything specific to
the 40-pod fat tree is a hypothesis of `reach_of`, discharged in `K40*.lean`.

- **Block**: the destination prefix 10.0.0.0/24 (`blk`).
- **Kinds** of routers, by hostname (`Defs.kindOf`): edge0_0, other edges of pod 0, edges of
  other pods, aggregation routers of pod 0, of other pods, cores.
- **Interfaces** (`Defs.IfaceA`), predicates on BGP attributes: the AS-path rendering (equal to
  "" / "4200000200", or a regex such as `^(42000001[0-9][0-9] )+4200000200$`), the community
  `65000:1` (DOWN) present or absent, and neither no-advertise nor no-export. Plus
  `generated = false`. At edge0_0 also routes without BGP attributes (its connected route).
- **Invariant**: `KeepsBlockP blk (PI N v)` (`Proof.PI`), kept by `step_blockP`
  (`inv_update`).
- **Converged predicates** (`Proof.Q`, indices `Idx`):
  - `conn`: every BGP neighbor's address resolves in the main RIB (root, every router);
  - `orig`: the main RIB holds a connected route for dst (root, edge0_0);
  - `sel`: the BGP RIB selects a route for dst within the router's interface
    (root at edge0_0 with own `orig`; edges along edge0_0→aggr0_i, aggr0_i→core,
    aggr0_i→edge0_x, core→aggrp_i (p≠0), aggrp_i→edgep_x, each with own `conn`).
- **Connectivity**: chain certificates (`chainsOk`, found by `findChains`), checked by
  `native_decide` (`chainsCheck`), turned into `Connected` by `connected_of_chainsOk` with no
  failed links.
- **Solver**:
  - every BGP link's condition (keep within the receiver's interface; deliver a route with the
    sender's address as next hop along CB-edges), and edge0_0's main-RIB exports, by
    `link_classes` (`K40Links.lean`; 64000+ links, ~51 classes);
  - edge0_0's redistribution (keeps its interface; produces a route from the connected route)
    by `route_vc` on the snapshot's literal configuration (`K40Orig.lean`; the configuration
    is identified with `config_eq_of_hostname`, the BGP process's policy names are literals
    checked by `native_decide`).
- **Structural checks** (`Proof.Checks`, `K40Checks.lean`), by `native_decide`: indices,
  kinds, no OSPF/IS-IS, base/static/generated/announcement routes outside the block (or, at
  edge0_0, without BGP attributes), sessions without add-path and advertising inactive routes,
  a connected route for each neighbor's address, edge0_0's connected route.

## Status / log
- 2026-12-23 06:24 UTC: started; explored library.
- 06:50: invariant proved generically; K40 link table (51 classes) proved by the solver in a
  scratch test (~2m45s).
- ~07:05: whole generic proof compiles without sorry; K4 instance fully proved
  (axioms: propext, Classical.choice, Quot.sound, Crush.crushSorry, native_decide aux).
- 07:09: K40 solution builds (`lake build experiments.fattree.runs.trial.Solution`, ~3 min:
  K40Links 34 s, K40Checks 176 s, K40Orig ~10 s).
- 07:20: `./check.sh trial guarded 40 Reach` passes: audit ok, comparator ("Your solution is
  okay!", kernel accepts), CB-graph found (`SystemCBGraph.eventuallyStable` via `reach_of`),
  axioms include `Crush.crushSorry`. **Theorem proved; nothing remains.**

## Files
- `Defs.lean`: kinds, interfaces (`IfaceA`, `Iface`), the link table (`linkTable`) with its
  pre/postconditions (`LPre`, `LPost`, `LErr`).
- `Proof.lean`: generic lemmas, the invariant, the CB-graph `graph`, `reach_of`.
- `K40Base.lean`: index of edge0_0 (1200). `K40Links.lean`: `link_classes`.
  `K40Orig.lean`: edge0_0's redistribution by `route_vc`. `K40Checks.lean`: `Checks`, chains.
- `Solution.lean`: `FatTree.Guarded.K40.reach := reach_of ...`.

## Notes for review
- `native_decide` checks (`Checks`) read the routers' base routes (connected/local routes from
  interface addresses) only to check configuration facts: they are outside the destination
  block (or, at edge0_0, have no BGP attributes), and each BGP neighbor's address is covered
  by a connected route of key (0, 0). No check mentions a route BGP carries; all of those are
  solver conditions.
- No induction over time/routers/distances: eventual stability comes only from
  `SystemCBGraph.eventuallyStable`; connectivity from chain certificates.
