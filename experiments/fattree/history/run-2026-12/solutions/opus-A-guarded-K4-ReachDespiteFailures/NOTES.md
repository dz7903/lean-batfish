# Notes: FatTree.Guarded.K4.reach_despite_failures

Wed Dec  9 23:27:01 UTC 2026 — start (budget 3h, started 23:21 UTC).

## Approach
- Block invariant (LeanBatfishLib `step_block`): the only routes for dst any router ever
  holds are a computed finite list `U i` (closure of export/import, `Defs.lean`), plus
  `AllFwd` (`step_fwd`). Checked with native_decide (`blockRouterCheck`, `fwdRouterB`).
- Under guarded, dst routes flow along a DAG (edge0_0 -> aggr0_x -> core -> aggr p_x -> edge).
- Liveness: generic lemma `ev_update`: if router i is live, reads fresh states of routers K
  that eventually always satisfy Q, and any update from such states gives P, then i
  eventually always satisfies P.
- `Upd i x`: x is the output of an update (main = mainRib of offered ⊇ base, dst best routes
  are exportable). Eventually stable for every router.
- `Has i x`: x.bgpBest has a dst route. Propagates along links whose export/import of
  every U-route succeeds (computed `linkOk`). edge0_0 originates.
- Computed "good" set for each failure (a,b): fixpoint; check all edges good for all pairs.

## Status
Wed Dec  9 23:37:57 UTC 2026 — DONE. `./check.sh trial guarded 4 ReachDespiteFailures` passes
("Your solution is okay!"). Nothing remains.

## Files
- `Defs.lean`: computed data and checks: `U` (closure of the dst routes each router can hold),
  `linkOkB` (every U-route of the sender that is a BGP route gets exported, imported as a dst
  route, with a next hop covered by a base route of the receiver), `originB`, `routerCheck`,
  `allCheck`; `goodArr` (routers reached from edge0_0 in n rounds over non-failed, linkOk
  links), `finalCheck` (every edge is good after 6 rounds, with no failure and for each failed
  link (a, sender of a's session)).
- `Ev.lean`: generic `ev_update` (live router + fresh links to routers eventually satisfying
  Q + update maps Q-states to P ⇒ eventually always P).
- `Helpers.lean`: `exports_mem'` (export with the full keep condition), `mem_mainRib_of_key`,
  `localBest_net`, `bgpCandidates_orig` (origination reaches the candidates),
  `bgpCandidates_protocol` (candidates are BGP routes, which excludes the connected route of
  edge0_0 from its BGP best paths).
- `Liveness.lean`: `Inv` (KeepsBlock + AllFwd, `inv_run`), `Upd` (after an update: main RIB
  is a mainRib over base routes; dst best paths are kept for export and are BGP routes),
  `has_link`, `has_origin`, `live` (induction over the rounds of `goodArr`), `ev_all`.
- `Solution.lean`: case split on F ([] or one link), then `live` for every edge.

Checks are by `native_decide` (`allCheck_ok`, `finalCheck_ok`, `size_eq`); the build of
`Liveness` takes ~1 min because `finalCheck` runs in the interpreter.
