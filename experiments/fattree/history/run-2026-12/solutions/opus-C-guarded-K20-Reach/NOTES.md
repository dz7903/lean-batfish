# NOTES — FatTree.Guarded.K20.reach

start: Mon Dec 21 17:58 UTC 2026

## Status

**Proved.** `./check.sh trial guarded 20 Reach` accepts the solution: comparator OK, the
theorem depends on `SystemCBGraph.eventuallyStable`, and its axioms are `propext`,
`Classical.choice`, `Quot.sound`, `Crush.crushSorry` (+ native_decide auxiliaries).
Building from scratch takes about 1.5 min (Defs ~30 s, Proof ~40 s).

## Files

- `Defs.lean`: roles, interfaces (predicates on route attributes), and the SMT-proved link
  conditions: `fitsVc` (`link_classes`, 8010 links in 32 classes), `deliverVc`
  (`link_classes`), `redistVc` (`route_vc`, redistribution at edge0_0).
- `Lemmas.lean`: two general facts about an update (`localBest_network`, `exports_mem_keep`).
- `Checks.lean`: structural facts about the network checked by `native_decide` (`allB`,
  `e00B`, `stepCheck`), turned into `Facts v`.
- `Proof.lean`: the invariant, the converged predicates, the CB-roots and CB-edges, the
  `SystemCBGraph` (`graph`) and `reach` from `graph.eventuallyStable`.
- `Solution.lean`: states `FatTree.Guarded.K20.reach` and takes it from `Sol.reach`.

## Approach

- Block = destination prefix 10.0.0.0/24. Roles by hostname: 0 = edge0_0, 1 = aggr0_*,
  2 = core, 3 = aggr p_* (p > 0), 4 = other edges.
- Interfaces `PR role` (on attributes; AS paths via `render` and regexes, communities by
  membership), used through `KeepsBlockP`:
  - 0: the connected route (no BGP attrs, protocol connected) or the local BGP route
    (`PLocal`: received from self, empty path, nonRouting, no 65000:1, no NO_EXPORT/NO_ADVERTISE);
  - 1: path "4200000200", no 65000:1; 2: path `^(4200000101 x3 )?420000010[0-9] 4200000200$`,
    no 65000:1; 3: path `^42001000[0-9][0-9] <core path>$`, has 65000:1; 4: any BGP route;
  - roles 1–4 also: not generated, not nonRouting, BGP attrs present.
- Invariant `Inv v X := KeepsBlockP blk (P v) X ∧ AllFwd X` (step_blockP + step_fwd).
- CB-graph (`SystemCBGraph`, index `Nat`):
  - `Q v 0 = QConn`: the addresses of v's BGP neighbors resolve in v's main RIB; at edge0_0
    the main RIB also has the connected route to the destination. A root for every router.
  - `Q v 1 = QRoute`: v selects a dst route satisfying the sender precondition, active in its
    main RIB (or edge0_0's local route). Root at edge0_0 (own [0]); edges along the delivery
    links 0→1, 1→2, 2→3, 1→4, 3→4 (own [0]).
  - Connectivity: `conn1`, by induction on the role (delivery links go from a role to a higher
    one); it only builds `Connected` proofs, i.e. the CB-graph's connectivity hypothesis.
- Link conditions: every BGP link keeps the interfaces (fits table, including main-RIB export
  of edge0_0's connected route), delivery links deliver a route with the sender's address as
  next hop (delivery table, errors excluded). Both by `link_classes` (SMT).

## Points for the reviewer

- `native_decide` checks structure only: topology/sessions, process settings, empty
  OSPF/IS-IS/statics/aggregates, `stepCheck`, `fwdRouterB`, and configuration-derived base
  routes (connected/local routes: outside the destination, except edge0_0's connected route
  whose literal attributes are checked; a connected route covering each session address).
- `attribute [local irreducible] network snapshot e00cfg role` keeps the elaborator from
  evaluating the 500-router model by whnf (this happened silently on K4).

## Milestones

- 18:10: K4/K20 prototype: link_classes proves fits and delivery tables; route_vc the
  redistribution.
- 18:20: full proof compiles on K4.
- 18:30: switched to K20; `check.sh trial guarded 20 Reach` passes.
- 18:34: final check after cleanup passes again (exit 0).
