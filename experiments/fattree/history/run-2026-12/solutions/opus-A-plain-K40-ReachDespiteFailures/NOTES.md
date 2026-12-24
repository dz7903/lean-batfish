# NOTES — FatTree.Plain.K40.reach_despite_failures

- date: Tue Dec 22 20:13 UTC 2026 — start.
- date: Tue Dec 22 20:29 UTC — generic export/import/candidate lemmas proved.
- date: Tue Dec 22 20:37 UTC — per-update lemmas proved (invariant, `edge0_0`, one hop).
- date: Tue Dec 22 20:49 UTC — **done**: `lake build experiments.fattree.runs.trial.Solution`
  succeeds and `./check.sh trial plain 40 ReachDespiteFailures` prints "Your solution is okay!"
  (audit ok; axioms: propext, Quot.sound, Classical.choice, native_decide auxiliaries).

## Status
Fully proved, no `sorry`. Nothing remains.

## Approach
The proof is generic in a structure `Params` (network, `edge0_0`'s index, destination, its
connected route `x0`, the route `y0` it originates, the redistribution policy, and an AS
"distance" `dist`), assuming `Hyps` (facts checked by one `native_decide` for K40).

1. **Per-router invariant `Inv`** (`Inv.lean`, `Update.lean: inv_update`), kept by every
   update whatever the (possibly stale) states read, so it holds at all times
   (`run_invariant_adm`):
   - every main-RIB route for the destination is a BGP route or a base route;
   - every best path for the destination at router `i` has AS path `pathOf L` (single ASes)
     with `okN dist L` (each AS no farther from `edge0_0` than the rest of the path is long),
     `D i ≤ |L|`, empty communities, BGP attributes, not generated; at `edge0_0` it is `y0`.
   This rests on: the plain export policy is the identity (`Basic.lean: process_export`), so
   exports/imports are computed exactly (`Export.lean`); exports come only from best paths
   (`Exports.lean`); candidates are classified (`Cands.lean`); `edge0_0` imports nothing for
   its own prefix (every path ends with its AS).
2. **One update** (`Live.lean`): `edge0_0` selects `y0` (path length 0) once its main RIB has
   its subnet (`Init`, true after any update); `short_hop`: if a router reads a neighbor whose
   best paths for the destination have ≤ L ASes and `L ≤ D i`, its own best paths have
   ≤ L+1 ASes (dominance by AS-path length: weight/local-pref/protocol equal for received
   routes) and exist; the import is never refused because every AS on such a path has
   distance < L ≤ D(i).
3. **Runs** (`Run.lean`, `Chain.lean`): eventually-forever facts propagate over working links
   (`eventually_update`, `eventually_read`); self links always work.
4. **Planes** (`Final.lean`): for each edge router `e`, 20 link-disjoint paths from `edge0_0`
   (`aggr0_j, core(20j), aggr p_j, e`, or `aggr0_j, e` in pod 0); with ≤ 19 failed links
   some plane is intact (pigeonhole `exists_not_mem` on the plane index `planeOf` of each
   failed link), and the chain lemma gives an eventually selected route at `e`.
5. **K40** (`Instance40.lean`, `Checks.lean`, `Solution.lean`): Bool/decidable checks of
   `Hyps` and of the plane paths, by `native_decide`. Pitfall: definitional unfolding of the
   concrete `network` blows the recursion limit, so terms indexed by the concrete network are
   defined generically (`x0G`, `pathForG`, ...), `e00n` is irreducible, and `P.N` is replaced
   by `network` with `simp only` rather than by defeq.
