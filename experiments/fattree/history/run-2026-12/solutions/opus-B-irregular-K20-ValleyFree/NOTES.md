# NOTES: FatTree.Irregular.K20.valley_free

- date: Tue Dec 22 13:58 UTC 2026 — start.
- date: Tue Dec 22 14:14 UTC 2026 — `Defs.lean` and `Checks.lean` done; every check passes.
- date: Tue Dec 22 14:25 UTC 2026 — **done**: `./check.sh trial irregular 20 ValleyFree` passes
  (audit ok, comparator accepts, CB-graph found: `SystemCBGraph.eventuallyStable`).

## Status

The theorem is proved, with no `sorry`. Nothing remains.

## Approach

The proof uses a converges-before graph (`Sol.graph : SystemCBGraph network.system (Quiet network)
Idx {}`). Eventual stability comes from `SystemCBGraph.eventuallyStable`. There is no other
argument for stability.

Files:
- `Defs.lean`: the block (the destination 10.0.0.0/24) and the routes each router may hold for
  it, `U`. `U` is the closure of what routers originate under export and import over every
  session, run for 6 rounds; it reaches its fixed point at 40420 routes. The file also holds the
  check on each router (`routerCheck`), the check on each link (`linkOk`), the roots
  (`rootsOf`) and the edges (`edgesOf`, one for each session on which the check passes).
- `Checks.lean`: `routers_ok` (`routerCheck` on all 500 routers) and `closure_ok` (every
  router's `sel` predicate is in the closure of the roots and edges). Both are proved by
  `native_decide`, which takes about 16 s.
- `Proof.lean`: the verification conditions, proved for any network `N` and route sets `U`
  that pass the checks. `valleyFree_of_checks` concludes from `SystemCBGraph.eventuallyStable`.
- `Solution.lean`: applies `valleyFree_of_checks` to `network` with the two checks.

The CB-graph:
- Invariant `Inv v s`: `KeepsBlock blk (U v) s` (kept by `step_block` with `blockRouterCheck`)
  ∧ `AllFwd s` (kept by `step_fwd`).
- Predicates (`Idx`):
  - `conn`: the next hop of every route of `U v` resolves in the main RIB. This is a root at
    every router: the connected /31 routes are in the main RIB, and `AllFwd` holds.
  - `orig`: the origin `edge0_0` holds its connected destination route in its main RIB. This is
    a root, shown with `mem_mainRib_of_only`.
  - `sel`: the router selects a BGP route for the destination and keeps it for export: the
    route is active in the main RIB, or it was originated locally and the router exports from
    its BGP RIB.
- Roots and edges:
  - root `sel` at `edge0_0`, with own predicate `orig`: the route is redistributed, survives
    `localBest` and is selected; `bgpCandidates_admin` rules out the connected route.
  - edges `u → v` for `sel`, with own predicate `conn`, over every session whose check
    `linkOk` passes: every route of `U u` with BGP attributes is exported and imported into
    `U v`. The edges follow edge0_0 → aggr0_i → cores → aggr p_i → edges p_x.
- Valley-free: every destination route in `U v` passes `vfB`, a computable form of
  `ValleyFree`. Because `KeepsBlock` holds, the selected routes are in `U v`.

Configuration review: the policies are valley-free. The DOWN community is added everywhere
(`additive`), the pod-0 aggregation routers are linked to all cores, and every aggregation
router has at least 9 cores.
