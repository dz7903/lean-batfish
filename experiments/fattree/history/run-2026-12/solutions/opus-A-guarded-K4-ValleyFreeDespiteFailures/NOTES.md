# Notes: FatTree.Guarded.K4.valley_free_despite_failures

- 2026-12-10 01:13 UTC: started.
- 2026-12-10 01:28 UTC: **done.** `./check.sh trial guarded 4 ValleyFreeDespiteFailures`
  passes: audit ok, the kernel accepts, axioms are the permitted ones plus `native_decide`.

## Status
Proved, with no `sorry` and no new axioms. Nothing remains.

## Files
- `Data.lean`: computed data and Boolean checks (interpreted, all small):
  - `U i`: the routes for dst = 10.0.0.0/24 that router `i` may hold. It is the closure of
    base routes, redistribution and export→import over every session (the same steps
    `blockRouterCheck` checks). Sizes are 2–8 routes per router.
  - `vfB`/`vfCheck`: every route of every `U i` is valley-free (it tries each split point).
  - `NH i`, `nhCovered`: each session's remote IP is covered by a connected base route.
  - `dstConn`, `rootOnly`, `rootOrig`, `rootNoImp`: facts about edge0_0 (index 12). Its only
    routing dst route in `U` is its connected route. It redistributes that route into BGP.
    It takes nothing for dst from its neighbors (its FROM-AGGR policy denies OWN), and it has
    no announcements or aggregates.
  - `sendChk`/`edges`: links `p → i` where every route of `U p` for dst (except edge0_0's
    connected route) exports and imports to a dst route at `i` whose next hop is in `NH i`.
    Every session has advertise-inactive and no add-path.
  - `reachN`: BFS from edge0_0 over `edges`, skipping failed links. `coverAll` checks that
    every edge router is reached with no failure and with every single failed pair `(a,b)`,
    `a ≠ b`.
  - `allChecks`: all the above, plus `stepCheck`, `blockRouterCheck`, `fwdRouterB`, the router
    indices, and that no router has a session with itself. It is proved by one `native_decide`.
- `Liveness.lean`: a generic lemma, `eventually_of_step`. If router `i` is live, reads its
  dependencies over fresh links, and each dependency eventually satisfies `Q` forever, and if
  an update from such readings gives `P`, then `P` eventually holds forever. It also has
  `eventually_forall_fin`.
- `RouterFacts.lean`: `exports_mem_adv`: with advertise-inactive, a router sends the export of
  each best path. `localBest_network` and `bgpCandidates_originated`: a redistributed route
  gives a candidate. `mainRib_routing`. (`exports_mem_main` is proved but not used.)
- `Proof.lean`:
  - Invariant `Inv` (KeepsBlock for `U` and AllFwd), proved with `run_invariant_adm`.
    `vf_of_inv` gives valley-freedom of every selected route.
  - `Base i`: the next hops in `NH i` resolve, and edge0_0's main RIB has `dstConn`. It holds
    after every update (from `mainRib_nonempty`, AllFwd and `resolvable_mainRib`).
  - `Sel i`: `bgpBest` has a dst route (not `dstConn` at the root).
    `sel_root_step` uses origination and `bgpCandidates_from` to rule out `dstConn`.
    `sel_child_step` uses export, import, resolution and `selectBgp_nonempty`.
  - `reach_ev`: induction on the BFS depth.
- `Solution.lean`: the theorem. It does case analysis on `F` (`[]` or `[(a,b)]`, with `a ≠ b`
  because no router links to itself), uses coverage for the edge routers, and combines over
  all routers.
