# VF, open, k=12 — notes

date: Fri Dec 18 20:05 UTC 2026 (start)
date: Fri Dec 18 20:31 UTC 2026 — DONE. `./check.sh trial open 12 ValleyFreeDespiteFailures`
passes (audit, build, comparator: "Lean default kernel accepts the solution").

## Status
`FatTree.Open.K12.valley_free_despite_failures` is fully proved: no `sorry`, no axioms beyond
the permitted ones and `native_decide`. There is one `native_decide`:
`fullCheck network = true`, about 13 s.

## Approach
Everything is proved for any `N : Network` that passes the computed checks
(`FatTreeProof.main_of_fullCheck`). `Solution.lean` only instantiates it. Making it generic
matters: elaborating a term like `network.routers[i]` for the concrete network makes Lean unfold
the whole network and overflow ("maximum recursion depth").

1. **Safety (invariant).** `U i` (Defs.lean) is a fixpoint: every route router `i` can ever
   hold for dst = 10.0.0.0/24. The invariant is `KeepsBlock blk (U i)`. The library's
   `step_block` wants announcements from outside to come from finite menus, which `Open` breaks,
   so `Block.lean` re-proves it (`step_block'`) and also accepts announcements that every external
   session refuses. `Wan.lean` proves that each core's FROM-WAN import refuses *any* route for
   dst: its first clause denies the INTERNAL prefix list (`firstDenies`, `importRoute_rejects`,
   proved by evaluating the policy interpreter on an arbitrary route). `vfCheck`: every route of
   every `U i` for dst is valley-free.
2. **Liveness.**
   - `Live.lean`: if a router updates infinitely often and its links to the routers in `R` work,
     a property that holds after every update reading `P`-states becomes eventually stable once
     those routers satisfy `P` forever.
   - `Step.lean`: an update keeps the invariant (`inv_update`) and always gives a
     "shaped" state (`shape_update`: the main RIB is `mainRib (base ++ routing best paths)`, and
     routing best paths have admin ≥ 1). The origin `edge0_0` selects a dst route once its own
     state is shaped (`origin_update`). If neighbor `j` is shaped and has a dst route, and
     `propB` holds for the link, then router `i` gets one (`has_update`; `propB` checks that every
     route of `U j` for dst that `j` could select is exported, imported, and resolves on a
     connected route of `i`).
   - `Chains.lean` + `chainCheck`: each edge router has 6 pairwise link-disjoint chains from
     `edge0_0` (edge0_0→aggr0_k→core6k→aggr_p_k→edge, or edge0_0→aggr0_k→edge0_x). With ≤ 5 failed
     links one chain has no failed link (pigeonhole, `exists_survivor`). Self-reads are fresh
     because no router has a session with itself (`hF` and `shapeB`).
   - `Main.lean`: an induction along the surviving chain, then the max over the edge routers.
