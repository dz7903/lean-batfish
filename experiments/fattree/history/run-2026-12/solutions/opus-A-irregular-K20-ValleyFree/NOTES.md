# NOTES — FatTree.Irregular.K20.valley_free

date: Tue Dec 22 11:45 UTC 2026 — start

## Approach
1. Safety (invariant, `run_invariant_adm`): every router keeps the destination block in a
   computed finite set `UD i` (closure of export/import from `edge0_0`), checked with
   `Network.blockRouterCheck` by `native_decide`; every route of `UD i` for `dst` is
   valley-free at `i` (checked by `native_decide`).
2. Liveness: layered along a parent tree (edge0_0 → aggr0_* → cores → aggr p_* → edge p_*).

## Progress
- Defs.lean: computed `UD` (routes each router can hold for dst, semi-naive closure) and Bool
  checks parameterized by `N` (indexing `network.routers[i]` directly blows maxRecDepth, so all
  lemmas are for a generic `N` with check hypotheses, instantiated at the end).
- Facts.lean: all checks pass by `native_decide` (fast in a lake build).
- Step.lean: main RIB form, selection uniqueness, invariant step (`step_block`), next hops
  resolve after any update (`res_of_step`), `hasDst_of_cand`.
- Cand.lean: origin candidate (redistribution), parent candidate (export/import), localBest.
date: Tue Dec 22 12:14 UTC 2026 — single-update lemmas all proved; next: run-level liveness.
- Run.lean: invariant over runs (`run_invariant_adm`), one-step unfolding of `run`, generic
  "eventually" lemma (live router + fresh reads ⇒ property of every later state).
- Live.lean: liveness by strong induction on rank (edge0_0 = 0, aggr0_* = 1, cores and
  edge0_x = 2, other aggrs = 3, other edges = 4); each non-origin router has a parent link
  (computed, `parLink`) from a lower rank whose every possible best route is exported,
  imported and resolvable. `main`: the property for any network passing `Checks`.
- Solution.lean: `valley_free := Sol.main ⟨facts⟩`.

## Status
date: Tue Dec 22 12:17 UTC 2026 — DONE. `lake build experiments.fattree.runs.trial.Solution`
succeeds and `./check.sh trial irregular 20 ValleyFree` reports "Your solution is okay!".
No sorry, no axioms beyond the standard ones and native_decide's.
