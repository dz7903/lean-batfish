# NOTES — FatTree.Guarded.K20.reach

- Start: Sun Dec 20 22:03 UTC 2026

## Approach
SystemCBGraph on `network.system`, indices `conn` / `base` / `sel`:
- Inv v s: `KeepsBlock block (U v) s` (block = dst only; U computed as a fixpoint, `Data.lean`)
  and `AllFwd s`.
- Q conn: every BGP link's remote IP resolves in the main RIB (root, every update).
- Q sel: some best path for dst that is active in the main RIB (or originated by the router).
- Roots: conn everywhere; sel at edge0_0 (own: base/conn). Edges along the valley-free tree.
- Connectivity: one chain per router (`chainsOk` with k = 0), then `SystemCBGraph.eventuallyStable`.

## Progress
- 22:29 `Data.lean` (U fixpoint: 42202 routes, reached at round 6 of 12), `Checks.lean`
  (all checks + chain certificate), `allB network (Uarr network)` evaluates to true in ~9 s.
  Note: elaborating `network.routers[i]` with concrete `network` hits maxRecDepth (the
  elaborator unfolds `network`), so the proof is generic in `N` with hypothesis `allB N UA`.
- `Lemmas.lean`: exports_mem' (also self-originated routes), localBest_network, mainRib lemmas.
- 22:33 `Proof.lean`: all verification conditions proved, generic in `N`/`UA` under `allB N UA`:
  `step_inv` (invariant via `step_block` + `step_fwd`), `conn_step`, `base_step`,
  `sel_origin_step` (root at edge0_0; its selected route must be its own non-routing route,
  since it imports nothing for dst, has no announcements/aggregates in the block),
  `sel_edge_step` (CB-edge: export/import computed over `U src`, next hop resolves by `conn`,
  selection nonempty, and the selected route is active since the main RIB is offered dst routes
  only from bgpBest). `graph : SystemCBGraph`, `reach_of` from `SystemCBGraph.eventuallyStable`
  with connectivity from `connected_of_chainsOk` (one chain per router, k = 0).
- 22:35 `Solution.lean`: `allB network (Uarr network) = true` by `native_decide`;
  `./check.sh trial guarded 20 Reach` passes (comparator OK, CB-graph found).

## Status
DONE. Nothing remains.

## Files
- `Data.lean`: `Uarr` — routes for dst per router (fixpoint of origination/export/import).
- `Checks.lean`: Boolean checks, `Idx`, `roots`, `edges` (all sessions passing `linkB`), `allB`.
- `Lemmas.lean`: generic lemmas about one update.
- `Proof.lean`: the CB-graph and `reach_of`.
- `Solution.lean`: the theorem.
