# NOTES — FatTree.Guarded.K12.valley_free

**Status: proved.** `./check.sh trial guarded 12 ValleyFree` → "Your solution is okay!"
(audit ok; only `native_decide` is the single check `FatTree.Guarded.K12.checks`).

## Timeline
- date: Fri Dec 18 08:19:50 UTC 2026 — started.
- date: Fri Dec 18 08:28 UTC 2026 — U computed (closure stabilizes at round 6, 5690 routes).
- date: Fri Dec 18 08:33 UTC 2026 — generic lemmas proved (Dyn, RLemmas, Live).
- date: Fri Dec 18 08:39 UTC 2026 — full proof checked by `check.sh`.

## Approach
- **Route lists** (`Data.lean`): `U i` = closure of the routes for `dst` that router `i` can hold,
  computed from base routes, redistribution, and export/import over every session
  (iterated 8 rounds; fixpoint reached at round 6).
- **Safety** (every time): invariant `Inv i x := KeepsBlock (·==dst) (U i) x ∧ AllFwd x`,
  kept by every update (`Blocks.step_block`, `Usable.step_fwd`), via `run_invariant_adm`.
  Every route of `U i` for `dst` is valley-free (`vfB`, checked).
- **Liveness**: `G j x` = `j` has a best path for `dst` that it exports (active in its main RIB,
  or self-originated and exported from the BGP RIB), and not a routing route of distance 0.
  - `root_step` (edge0_0, index 108): the connected route in the old main RIB is redistributed
    (`bgpCandidates_redist`, `localBest_cover`), so a best path exists; it is not the connected
    route (`bgpCandidates_admin`: candidates have distance ≥ 1), so it is self-originated.
  - `child_step`: the parent's best path is exported (`exports_mem'`) and imported with a next hop
    covered by a connected route (`resolvable_mainRib`, `Conn`), so a candidate exists
    (`bgpCandidates_mem`) and a best path (`selectBgp_nonempty`); it is active since all routing
    routes for dst offered to the main RIB are in `U j` with the same (admin 20, metric 0).
  - Ranks by hostname (edge0_0 0, aggr0_* 1, cores/edge0_* 2, aggr 3, edges 4); the checks find
    for each non-root router a parent link to a lower rank. Strong induction on rank, with
    `Dyn.lean` (fairness: eventually-always passes over reads; finitely many routers combine).
- All network facts are in one Bool `Proof.allB network Proof.U` (`Checks.lean`), proved by one
  `native_decide`; `Assemble.lean` derives the theorem for any network passing it.

## Files
`Dyn.lean`, `RLemmas.lean`, `Live.lean`, `VF.lean` (generic), `Data.lean` (U), `Checks.lean`,
`Assemble.lean`, `Solution.lean`.
