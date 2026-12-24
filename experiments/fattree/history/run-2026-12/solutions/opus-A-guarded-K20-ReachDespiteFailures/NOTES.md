# NOTES — FatTree.Guarded.K20.reach_despite_failures

Start: Mon Dec 21 00:21 UTC 2026

## Approach
1. Invariant (all times): every router keeps the block {dst} in a computed finite set U(i)
   (`KeepsBlock`, via `step_block`), plus `AllFwd` (via `step_fwd`). U is computed in
   `Defs.lean` (Gauss-Seidel sweep in tier order; validated by `blockRouterCheck`).
2. Liveness per hop k → i (`Step.lean`): if k is `Good` (selects a dst route ≠ the connected
   route of edge0_0 that it exports: active in main or self-originated) and i has updated
   once (`Upd`), then after i's update it is `Good`. Checks per hop by computation over U(k)
   (`hopOK`). edge0_0 becomes Good by itself (`good_update_e00`).
3. Combinatorics: each edge router has 10 link-disjoint paths from edge0_0 (`pathsFor`);
   9 failed links cannot hit all of them (`exists_free`).
4. All computations in one `native_decide` (`Checks.lean`, `allChecks_ok`).

## Status
- 00:38 all checks evaluate to true; `allChecks_ok` builds.
- 00:41 `Step.lean` (single-update lemmas) builds: inv_update, upd_update, good_update,
  good_update_e00.
- Remaining: run-level plumbing (Run.lean), final assembly (Solution.lean).
- 00:45 Run.lean (run-level plumbing), FactsProof.lean, Main.lean (generic theorem `main`
  for any network passing `allChecksN`), Solution.lean all build.
  `./check.sh trial guarded 20 ReachDespiteFailures` → "Your solution is okay!".

## Done
The theorem is proved. Nothing remains.

## Files
- `Defs.lean`: computed U (dst routes per router), hop check `hopOK`, the 10 paths per edge.
- `Checks.lean`: all Boolean checks, `allChecks_ok` by `native_decide` (one evaluation).
- `Generic.lean`: exports of self-originated routes, `localBest` keeps every network,
  pigeonhole `exists_free`.
- `Step.lean`: facts (`Facts`) and single-update lemmas.
- `FactsProof.lean`: `Facts` from the checks.
- `Run.lean`: invariants on runs, eventual goodness along working links (`good_path`).
- `Main.lean`: combinatorics over failed links and the generic theorem.
