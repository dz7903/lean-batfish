# NOTES — FatTree.Guarded.K4.valley_free

## Status: PROVED
`./check.sh trial guarded 4 ValleyFree` passes ("Your solution is okay!"). No sorry, no axioms
beyond propext/Quot.sound/Classical.choice and native_decide's.

## Files
- `Defs.lean` — computed data and Boolean checks, all closed by `native_decide`:
  `UU`/`Uf` (per-router universe of routes for dst 10.0.0.0/24: a fixpoint of redistribution,
  export, import), `blockOk` (`blockRouterCheck` for every router), `vfOk` (every dst route of
  `Uf i` is valley-free at `i`), `allOk` (per-router facts: index, base routes admin 0 metric 0,
  no multipath/aggregates/announcements/external peers, keepsAdmin, session distances >= 20,
  depth < 5; for edge0_0: it redistributes its connected dst route and its candidate dst routes
  are its own; for the others: a parent link to a router of smaller depth carrying every candidate
  dst route of the parent to them with a next hop resolvable through a connected route, and dst
  routes of `Uf j` have admin 20 metric 0), `N.stepCheck` (updates never fail).
- `Sched.lean` — generic: `eventually_forall` (finite conjunction of eventual properties) and
  `eventually_update` (if eventually all routers satisfy R, and any update reading R-states
  gives G, then eventually the router satisfies G forever; uses fairness: freshness + liveness).
- `Lemmas.lean` — `mem_mainRib_of_min`, `localBest_network`, `exports_mem'` (export of a best
  path kept because active *or* own with `exportBgpFromBgpRib`).
- `Proof.lean` — safety invariant `Inv` (KeepsBlock via `step_block`), `MainOk` (main RIB is
  `mainRib rs` with base ⊆ rs, so connected next hops resolve), `Good` (selects a dst route that
  gets exported), `good_step` (non-origin), `good_origin` (edge0_0), `stage` (induction on depth:
  eventually every router of depth < d is Good).
- `Solution.lean` — the theorem: from `stage 5` every router selects a dst route; every selected
  route is in `Uf i` (invariant), hence valley-free (`vfOk`).

## Log
- Thu Dec 10 01:05:04 UTC 2026: started, plan fixed (computations in /tmp/exp confirm checks pass)
- Thu Dec 10 01:06:53 UTC 2026: Defs.lean (all native_decide checks pass), Sched.lean (generic fairness lemma), Lemmas.lean (localBest, exports_mem', mainRib) build
- Thu Dec 10 01:10:56 UTC 2026: Proof.lean: invariant (inv_run), MainOk, good_step (non-origin update) proved
- Thu Dec 10 01:12:13 UTC 2026: good_origin and layered liveness (stage) proved; writing Solution.lean
- Thu Dec 10 01:12:46 UTC 2026: Solution.lean done; ./check.sh trial guarded 4 ValleyFree passes
