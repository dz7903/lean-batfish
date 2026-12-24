# NOTES — FatTree.Guarded.K20.valley_free

Started: `date` → Mon Dec 21 20:56 UTC 2026

## Status: PROVED
`./check.sh trial guarded 20 ValleyFree` → "Lean default kernel accepts the solution / Your
solution is okay!" (Mon Dec 21 21:20 UTC 2026). No sorry, no axioms beyond the permitted ones and
one `native_decide`.

## Files
- `Dyn.lean` — generic run lemmas: `ea_of_update` (if an update of router `i` gives `Q`
  whenever the read states satisfy requirements that each hold eventually-always, then `Q`
  holds of `i` eventually-always, under a fair schedule), `ea_all`.
- `RLemmas.lean` — router facts: `exports_mem'` (export of a best path that is self-originated
  or active), `localBest_network`, `origin_cand` (a redistributed route gives a candidate),
  `resolved_of_cover` (next hop resolves when a connected route covers it), `cand_proto`
  (candidates in the block are BGP-protocol routes).
- `Defs.lean` — computed data: `UU` (closure of the routes for 10.0.0.0/24 each router may hold,
  by iterating export/import over all sessions), BFS feeder distances `dist`/`feed`, and the
  Boolean checks `c1`..`c9`, `allChecks`.
- `Proof.lean` — `valley_free_of_checks`: any network `M` passing `allChecks M U o d f` satisfies
  `EventuallyStable (Quiet M) M.init (ValleyFree.Requirement M)`.
- `Solution.lean` — instantiates it for K20 with `native_decide`.

## Approach
1. Safety (all times): invariant `KeepsBlock blk (U i) ∧ AllFwd` (library `step_block`,
   `step_fwd`), checked by `blockRouterCheck`. So every selected route for the destination is
   in `U i`, and every route of `U i` is checked valley-free (`vfB`, sound by `vf_sound`).
2. Liveness: `Live i x` = x selects a BGP route for the destination that it exports (active or
   self-originated). Origin `edge0_0`: once its main RIB was built by an update (has the
   connected /24), it originates and selects a route. Other routers: fed by a neighbour at
   smaller BFS distance (`c8`), every route of the neighbour's `U` passes export + import and
   the next hop is covered by a connected route; induction on distance (max 4).

## Timings
- `allChecks` evaluation ≈ 1–2 min with `#eval`; `native_decide` in the build took ≈ 7 s.
