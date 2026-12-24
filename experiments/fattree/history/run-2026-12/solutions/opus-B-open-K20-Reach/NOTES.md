# NOTES — FatTree.Open.K20.reach

Started: Mon Dec 21 23:45 UTC 2026

## Approach (SystemCBGraph, `eventuallyStable`)

* Block = {dst}. `U i` = routes for dst router `i` may ever hold: a fixpoint of
  base/redistribution/export+import over the BGP links, computed in Lean (≈42k routes at k20).
* Invariant `Inv v s := KeepsBlock (· == dst) (U v) s`, kept by `step_block` (library), with
  a per-update menu equal to the actual input; the WAN imports of dst are rejected by
  `Reject.lean` (first statement of FROM-WAN denies prefix list INTERNAL ∋ 10.0.0.0/24).
* Indices (Nat): 0 = conn (every BGP neighbour's next hop resolves in the main RIB), 1 = orig
  (edge0_0's main RIB has its connected dst route), 2 = best (router selects a dst route that
  it will export).
* Roots: (v,0) for all v; (edge0_0,1); (edge0_0,2) own [1].
  Edges: (u,2) → (v,2) own [0] for each BGP link passing a computed check (export of every
  candidate route of `U u` over the link is imported by v with next hop = session remote IP).
* Connectivity of every (v,2) by `closure` membership; final property from Inv + Q v 2 and a
  computed check that every route of `U v` for dst is `FromOrigin`.

## Status
* `Reject.lean`: done (policy that starts with "deny prefix-list L" rejects every route in L).
* `Lemmas.lean`: done (mainRib keeps an unbeaten route; exports with the keep condition;
  originated routes give candidates).
* `Checks.lean` / `Routes.lean`: checks and the fixpoint U; on k4 and k20 `allChecks` evaluates
  to true (k20: ~2m20 in the interpreter).
* `Graph.lean`: generic proof, no sorry: `cbGraph` (SystemCBGraph) and `reach_of_checks`
  (via `SystemCBGraph.eventuallyStable`). Tested end-to-end on k4 (scratch file).
* `Solution.lean`: instantiates for k20 with one `native_decide` of `allChecks`.

Tue Dec 22 00:02:51 UTC 2026: generic proof complete, building k20 solution.

## Result
Tue Dec 22 00:16:21 UTC 2026: **done.** `lake build experiments.fattree.runs.trial.Solution` succeeds and
`./check.sh trial open 20 Reach` reports "Your solution is okay!" and "the proof uses a CB-graph"
(through `FatTreeTrial.reach_of_checks` → `SystemCBGraph.eventuallyStable`). Axioms: propext,
Classical.choice, Quot.sound and the native_decide axioms of `FatTreeTrial.K20.e0` and
`FatTreeTrial.K20.checks`. Sanity check: the same native_decide with 3 closure rounds instead
of 8 is rejected as false.

Files: `Reject.lean` (WAN import rejects dst), `Lemmas.lean` (update facts), `Checks.lean`
(checks, Q, roots, edges), `Routes.lean` (fixpoint U, data only), `Graph.lean` (generic
SystemCBGraph + conclusion), `Solution.lean` (k20 instance).
