# NOTES — FatTree.Guarded.K4.reach

Started: Wed Dec  9 22:41 UTC 2026

## Approach
- Block invariant (LeanBatfishLib `step_block`) for the block {dst}: per-router finite set U_i
  of dst routes, computed by a closure (`iterU`, 7 rounds), checked by native_decide.
- AllFwd invariant (`step_fwd`).
- Started_i: after its first update, router i's main RIB has a route for each prefix of its
  base routes (connected /31s), so next hops of learned routes resolve.
- Dst propagation is a DAG: edge0_0 (lvl0) -> aggr0_* (1) -> cores (2) -> aggr p>0 (3) -> edges (4).
  Good_i: some best route for dst in U_i, exportable (active in main, or self-originated).
  Update lemma: if a parent (lower level, via a checked link) is Good and i Started, the
  update of i is Good. Fairness lemma lifts this to "eventually forever", level by level.

## Status
- 22:52 UTC: **Proved.** `lake build experiments.fattree.runs.trial.Solution` builds and
  `./check.sh trial guarded 4 Reach` reports "audit: ok" and "Your solution is okay!".
  Nothing remains.

## Files
- `Eventually.lean`: fairness lemma `eventually_of_update` (+ `uniform_eventually`).
- `Lemmas.lean`: generic facts: `exports_mem'` (export of an active or self-originated best
  path), `importRoute_protocol`, `bgpCandidates_cand` (no candidate is a routing non-BGP route),
  `localBest_network`, `bgpCandidates_originated`, `mem_of_mainRib`, `nonRouting_of_mainRib`.
- `Defs.lean`: `U` (closure), `lvl`, Bool checks (`blockB`, `fwdB`, `bgpB`, `otherB`,
  `originB`, `indexB`, `linkOkB`).
- `Update.lean`: checks by `native_decide`; `Inv`, `Started`, `Good`; `inv_update`,
  `started_update`, `resolved_of`, `good_of_cands`.
- `Steps.lean`: `good_update_child`, `good_update_origin`.
- `Solution.lean`: assembly, induction on the level (0..4).
