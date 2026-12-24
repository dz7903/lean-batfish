# NOTES — FatTree.Open.K20.valley_free

## Status

**Proved.** `./check.sh trial open 20 ValleyFree` passes: comparator accepts, the theorem depends
on `SystemCBGraph.eventuallyStable`, and its axioms include `Crush.crushSorry`.

## Approach

- **Block:** the destination `dst` (10.0.0.0/24). **Invariant:** `KeepsBlockP blk (P v)` with a
  symbolic interface per role (`Defs.lean`, `PR`):
  - `origin` (`edge0_0`): empty AS path, received from itself, no DOWN/no-advertise/no-export;
  - `podAggr` (`aggr0_i`): path `^4200000200$`, no `65000:1` (DOWN);
  - `core`: `^(aggr0_i | aggr0_1 ×4) 4200000200$`, no DOWN;
  - `aggr` (pods 1..19): a core, then as at the cores, with DOWN;
  - `podEdge` (`edge0_x`, x > 0): as at the cores; `edge` (pods 1..19): an aggregation router of
    pods 1..19, then as at `aggr`.
  - All also say: not non-routing (but `origin`), not generated, no no-advertise/no-export.
- **Link conditions, by the SMT solver** (`Links.lean`, `link_classes`):
  - `keepT`: every BGP session (8000, plus the main-RIB exports of `edge0_0`), the transfer of a
    route of the sender's interface gives only routes of the receiver's interface (with BGP
    attributes): 32 classes.
  - `delivT`: the sessions edge0_0→aggr0_i, aggr0_i→core, aggr0_i→edge0_x, core→aggr p_i,
    aggr p_i→edge p_x: the transfer delivers a route of the receiver's interface whose next hop
    is the session's remote address: 25 classes.
  - Building `Links` takes about 2 minutes.
- **WAN:** the cores' import from the WAN rejects `dst` (`rejectsNet`, a configuration check, with
  the library's `import_none_of_rejects`).
- **Redistribution:** the residual of each router's redistribution policy for `dst` (computed
  by `resolvePolicy`, compared by `native_decide`) rejects at every router but `edge0_0`; at
  `edge0_0` it is a small literal tree (`treeO`), from which `redist_origin` gives the
  originated route's attributes.
- **CB-graph** (`Graph.lean`, `Final.lean`), index `Bool`:
  - `false` (`NhQ`): the next hops of the router's sessions resolve in its main RIB (and at
    `edge0_0` its connected route for `dst` is in the main RIB). Root at every router.
  - `true` (`SelQ`): a best path for `dst` with BGP attributes that the router exports (active in
    the main RIB, or originated by the router). Root at `edge0_0` (own `false`); an edge over
    every session of `delivT` (own `false`).
  - Connectivity of all `(v, true)`: closure in 7 rounds, by `native_decide`.
  - Conclusion: `SystemCBGraph.eventuallyStable`.
- **Valley-free from the interfaces** (`Decode.lean`): the rendering found by a regex has only
  digits and spaces (Cre inclusion), so the path is made of single ASes; for each length the
  regex allows, each AS is in the set of ASes of a tier (Cre inclusions per position,
  `checkAll`), and the tiers are valley-free; lengths not allowed are excluded by inclusions.
  All by `native_decide` on regex/Cre facts and the topology (`tierAsesOk`).
- **Computed checks** (`Checks.lean`, `routerOk`): configurations equal to the snapshot's,
  roles/tiers, configured routes (connected/local, from the interfaces), OSPF/IS-IS absent,
  session flags, residuals of the redistribution policies, multipath off, `exportBgpFromBgpRib`.
  These mention configuration literals, including the routers' configured connected routes;
  no route of the interfaces.

## Files

`Defs` → `Links` (solver) → `Decode`, `Lemmas` → `Checks` → `Main` (invariant) → `Graph`
(roots/edges) → `Final` (CB-graph, property) → `Solution`.

## Log

- date: Tue Dec 22 04:28 UTC 2026 — start.
- date: Tue Dec 22 05:12 UTC 2026 — Defs, Links (both tables proved by the solver), Decode,
  Lemmas, Checks, Main (invariant) done.
- date: Tue Dec 22 05:19 UTC 2026 — Graph, Final, Solution done; `check.sh` passes.
- date: Tue Dec 22 05:22 UTC 2026 — final `check.sh` run after cleanup: passes.
