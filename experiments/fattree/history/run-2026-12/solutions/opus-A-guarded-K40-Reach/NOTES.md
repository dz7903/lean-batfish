# NOTES — FatTree.Guarded.K40.reach

Started: Wed Dec 23 04:49:08 UTC 2026

## Status: PROVED

`./check.sh trial guarded 40 Reach` → "Your solution is okay!" (Wed Dec 23 05:09 UTC 2026).
No `sorry`, no axioms; one `native_decide` (`FatTree.Guarded.K40.Data.checks`, ~8 s).

## Files

* `Compute.lean` — computations, generic in the network:
  - leaves: routers all of whose export sessions use a policy whose analysis (`accCall`)
    refuses the destination (`silentB`): the edge routers other than `edge0_0`; they send
    nothing for dst, so no route set is tracked for them (that keeps the computation small:
    tracking the edges' 400+ possible routes each would take hours at 40 pods);
  - `computeC`: for non-leaves, the routes for dst the router may have as BGP candidates
    (fixpoint of origination from base routes and export+import of neighbors' `C`);
  - `ranks`: BFS from the root along links (`linkOK`) on which every route of the sender's
    `C` gets through export and import, for dst, with a next hop resolved by a connected
    base route;
  - `allChecks`: `stepCheck` (updates never fail), `fwdRouterB`, router indices, shape (no
    OSPF/IS-IS/conditional statics/generated routes, `exportBgpFromBgpRib`, no multipath, no
    add-path), candidates within `C` (`candOK`), selected routes are sent on (`keepOK`: either
    self-originated, or the minimal main-RIB key among `C`), the root originates dst
    (`rootOK`), every non-root has a non-leaf parent of lower rank (`parentOK`).
* `Lemmas.lean` — facts about one update: exports come only from best paths
  (`exports_from_best`), a kept best path is exported (`exports_mem_keep`), the shape of an
  update (`step_shape`), `localBest_network`, `mem_mainRib_of_min`, `cands_of_redistribute`.
* `Eventually.lean` — generic: under a fair schedule, if an update of router `i` establishes
  `Q i` whenever its dependencies satisfy `R`, and those hold eventually forever, then `Q i`
  holds eventually forever.
* `Proof.lean` — `reach_of_checks`: invariant (AllFwd; for non-leaves, main-RIB dst routes ∈
  base ∪ C, best paths for dst ∈ C), then `Q0` (main RIB built from base routes) eventually,
  then `Q` (selects a dst route, and sends it on if not a leaf) by strong induction on rank.
* `Solution.lean` — instantiates with the 40-pod network, `native_decide` on `allChecks`.

## Log
- 04:55 design; k4/k12 checks true; k40 checks true in 8 s.
- 05:05 all lemmas proved, generic theorem `reach_of_checks` compiles.
- 05:09 `check.sh` passes.
