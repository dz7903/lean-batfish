# NOTES — FatTree.Plain.K20.valley_free

- start: Sat Dec 19 11:12:42 UTC 2026

## Status: PROVED
`./check.sh trial plain 20 ValleyFree` → "Your solution is okay!" (audit ok, comparator accepts;
axioms: propext, Quot.sound, Classical.choice and native_decide's auxiliary axioms).

## Approach
Induction on BGP distance `D` (Bellman-Ford, computed) from edge0_0:
* **Invariant** (`Step.lean`, `inv_always`): every best route for 10.0.0.0/24 at router i has an
  AS path that is a `Walk` back to edge0_0 along links (each hop's AS is the sender's AS).
  Holds at all times from empty tables, by `run_invariant_adm`.
* **One update** (`Live.lean`, `update_best`): if a router reads (a) states satisfying the
  invariant, (b) its own main RIB with its connected link routes (so next hops resolve), and
  (c) away from edge0_0, a parent (neighbor at distance D-1) whose best dst routes all have
  length D-1, then all its best dst routes have length D (dominance by AS-path length over
  `prefCmp`, `selectBgp_dominant`), and it has one. edge0_0 selects its own route (empty path):
  learned routes can't reach it (its AS is on every walk).
* **Dynamics** (`Dyn.lean`): fairness gives eventually-fresh reads and infinitely many
  updates; `best_layer` proves "eventually forever shortest" by induction on D.
* **Valley-free** (`Walk.lean`, `walk_tiers`): a walk of length D to an edge router has
  up-then-down tiers, via a computed layering (`UP`/`VF` arrays) checked locally.
* Concrete facts (`Facts.lean`): one Bool check `allOk` (links, sessions, policy shapes, base
  connected routes, distances, layering, AS uniqueness) and `stepCheck`, by native_decide.
* Policies (`Policy.lean`): the peer export policy and the redistribution policies are
  evaluated symbolically by `simp`.

## Files
Facts, Policy, Walk, Routes, Step, Select, Live, Dyn, Solution.
`attribute [local irreducible] FatTree.Plain.K20.network` avoids the elaborator unfolding the
(huge) network term.
Sat Dec 19 11:43:55 UTC 2026
