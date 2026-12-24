verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-plain-K40-ValleyFree, 1439 lines).

- Eventual stability by `(cbGraph H).eventuallyStable` (Graph.lean:92, in `valley_free_of`,
  applied in Solution.lean:38) on `cbGraph : SystemCBGraph N.system (Quiet N) Bool {}`
  (Graph.lean:67), targets `(v, true)` for every router; connectivity from the library's
  `findChains`, checked by `chainsOk` with k = 0 (`chainsB`, under `native_decide`) and read
  back by `connected_of_chainsOk`.
- The CB-graph is the argument: predicates `false` (main is a `mainRib` and holds the base
  routes with admin/metric 0) and `true` (a dst best route exists and every dst best route has
  AS-path size d v) (`Q`, Conv.lean:69). Roots (Graph.lean:17): `false` at every router
  (`root_conn`), `true` at edge0_0 with own `[false]` (`root_dst`). Edges (Graph.lean:30):
  `true u -> true v` with own `[false]` over every session with d v = d u + 1 (`edge_dst`,
  using `selectBgp_dominant`). The requirement follows from `Q v true` plus `Good`
  (`valleyFree_of_good`).
- No induction of its own toward stability: the only `induction` (Cands.lean:126) is over a
  folded list in `localBest_exists`. The distances `d` come from `distArr` (Compute.lean:12),
  an untrusted relaxation whose result is only a parameter: `hypsB` re-checks `d o = 0`,
  `d v <= d u + 1` on every session and the tier shape (`LinkOk`), so no fact about stability
  rests on it.
- Invariant `Inv` (Step.lean:23): every dst best route is `Good` (single-AS segments with
  `d w + k + 1 <= length`, length >= d v, tier list `T (d v)` at length d v) and has `Attr`
  (BGP attrs, no communities, not generated); main dst routes are base routes or best routes.
  Proved by hand (`inv_update`). `native_decide` checks `hypsB` (network facts, Checks.lean)
  and `chainsB`.
