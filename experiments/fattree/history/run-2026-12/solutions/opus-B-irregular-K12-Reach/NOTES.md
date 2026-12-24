# Trial: FatTree.Irregular.K12.reach

Started: Fri Dec 18 20:51 UTC 2026

## Approach (SystemCBGraph)
- Indices `Idx = conn | dst`.
- Invariant `Inv v X := KeepsBlock blockD (UD v) X ∧ AllFwd X` where `blockD p := p == dst`
  and `UD` is a per-router list of routes for dst computed as a closure (origination +
  export/import over every BGP link), checked by `Network.blockRouterCheck` (native_decide),
  so `step_block` / `step_fwd` give `inv_update`.
- `Q v conn`: v's main RIB resolves the session next hops `nhs v`, and holds its base routes
  for dst (edge0_0's connected route). Root for every router (from `r.base`).
- `Q v dst`: some best path for dst, a BGP route, that the router exports (active in main, or
  locally originated with `exportBgpFromBgpRib`).
- Root `edge0_0 dst` (own `conn`): origination from the connected route; selection is forced to
  a BGP route by `selectBgp_dominant` (prefCmp check on UD pairs).
- Edges `u → v` (own `conn`) for every BGP link whose export/import check passes on all of
  `UD u`; `Q v dst` from `bgpCandidates_mem` + `selectBgp_nonempty` + main RIB.
- Connectivity checked by `closure` with a small number of rounds.

## Files
- `Checks.lean`: the closure `UD`, the roots and edges, and the Boolean checks (`allOk`).
- `Lemmas.lean`: `localBest_network` and `exports_mem'` (an `exports_mem` that also covers
  locally originated best paths when the router exports from its BGP RIB).
- `Proof.lean`: the `SystemCBGraph` (`graph`) and `reachOfOk : allOk = true → reach`,
  concluded from `SystemCBGraph.eventuallyStable`.
- `Solution.lean`: `allOk = true` by `native_decide`, then `reach`.

## Status
- Fri Dec 18 21:16:05 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds with no
  errors or sorry; `./check.sh trial irregular 12 Reach` reports "Your solution is okay!" and
  "the proof uses a CB-graph" (via `SystemCBGraph.eventuallyStable`).
- Computed facts: the closure UD is stable after 6 rounds (5452 routes in total); 847 CB-edges;
  every `(v, dst)` is reached from the roots within 8 rounds of `closure`.
- Nothing remains.
