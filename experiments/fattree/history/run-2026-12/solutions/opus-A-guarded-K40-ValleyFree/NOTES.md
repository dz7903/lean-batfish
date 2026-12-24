# Notes: FatTree.Guarded.K40.valley_free

- 2026-12-23 11:48 UTC start.

## Approach

The proof is generic in the network (`FatTree.Sol.main_thm` in `Proof.lean`,
`FatTree.Sol.of_checks` in `Compute.lean`): any network passing a set of Boolean checks
(`Checks.lean`) satisfies the property. The checks are run on the 40-pod network by
`native_decide` (`K40Rest.lean`, and the block check split into 16 slices `K40Block<k>.lean`
so that lake builds them in parallel).

1. **Safety.** `U i` (computed in `Compute.lean`, `closedH`: worklist closure of
   origination / export / import, restricted to the destination prefix) over-approximates the
   routes for `dst` that router `i` can hold. `Inv` = `KeepsBlock blk (U i)` (library
   `step_block`, checked by `blockRouterCheck`) ∧ `Act` (each best path for `dst` comes from a
   BGP candidate — distance ≥ 20 or non-routing, via `bgpCandidates_admin` — and is sent:
   either self-originated, or active in the main RIB, via `mem_mainRib_of_min`). Kept by every
   update (`inv_step`), hence at all times (`run_invariant_adm`). Every route of `U i` for `dst`
   is valley-free (`vfOkB`, with AS tiers looked up in a hash table checked against
   `tierOfAs`).
2. **Liveness.** Levels/parents computed from `edge0_0` (`levels`). Root: originates `dst`
   from its connected route (`root_step`, `bgpCandidates_orig` + `localBest_net`). Child:
   every route the parent may select is exported, imported, and its next hop resolves via a
   connected route the child's main RIB always has after its first update (`Res`,
   `resolvable_mainRib`) (`child_step`). Fairness turns this into "eventually always selects"
   (`live_gen`, `stays`), induction on levels (`live_all`), uniform time (`uniform`).

## Status
- 12:05 UTC: generic checks pass on k4, k12, k20.
- 12:10 UTC: whole generic proof compiles; end-to-end proof for k4 (TestK4.lean) checks with
  native_decide and only the allowed axioms.
- 12:11 UTC: building the 40-pod solution (closure ≈ minutes per module; 17 modules in
  parallel).
- 12:13 UTC: **done.** `lake build experiments.fattree.runs.trial.Solution` succeeds (≈ 1.5 min
  wall: 16 block slices ≈ 60 s each in parallel, `K40Rest` 84 s), and
  `./check.sh trial guarded 40 ValleyFree` reports "Your solution is okay!" (audit ok; axioms:
  propext, Quot.sound, Classical.choice and the native_decide axioms).

## Files
- `Lemmas.lean`: generic run lemmas (`run_active`, `stays`), `exports_mem'`,
  `mem_mainRib_of_min`, `localBest_net`, `bgpCandidates_orig`.
- `Checks.lean`: Boolean checks (block, act/admin, liveness levels, valley-free).
- `Proof.lean`: the generic proof (`main_thm`).
- `Compute.lean`: closure computing `U` (`closedH`; it skips edge routers other than edge0_0
  as senders — only a heuristic for speed, the checks evaluate every route), sliced block
  check, `of_checks`.
- `K40Data.lean`, `K40Block0..15.lean`, `K40Rest.lean`, `Solution.lean`: the 40-pod instance.

Nothing remains.
