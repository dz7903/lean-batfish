# NOTES — plain K4 ValleyFreeDespiteFailures

Started: Wed Dec  9 20:34:04 UTC 2026

## Approach (plan)
- Invariant: dst-block of each router kept within a finite route set U_v (Blocks.lean, `KeepsBlock`),
  U = all routes along simple paths from edge0_0 (~18k simple paths in the K4 graph).
- Converged predicates: router has connected routes in main RIB; best dst routes have AS-path length ≤ dist(v).
- Chains (link-disjoint) checked by `chainsOk`; conclusion via `SystemCBGraph.eventuallyStable_chains`.

## Milestone 1 — Wed Dec  9 20:48:07 UTC 2026
- Defs.lean: U (closure of dst routes per router, ~36k routes; computed in 7s with hash sets),
  checks blockCheck (~100s), routerCheck, learnedCheck, originCheck, edgeCheck, finalCheck: all evaluate to true.
- Lemmas.lean: generic lemmas (mainRib membership, exports with keep, importRoute receivedFrom,
  localBest existence, prefCmp on path length, valley-free decision) — compiled.
- Next: Solution.lean: SystemCBGraph with I = {conn, best}; roots conn (all), best (edge0_0, own=[conn]);
  edges u→v along dist+1 links (own=[conn]); eventuallyStable_chains with k=1.

## Milestone 2 — DONE — Wed Dec  9 20:55:31 UTC 2026
- Graph.lean: VCs proved — invariant (step_block), root `conn` (connected routes are in the main RIB),
  root `best` at edge0_0 (redistributed connected route is the only BGP candidate), edges u→v
  (the route from u is a candidate, it is short; all candidates have equal weight/local-pref, so
  shorter AS paths dominate by `selectBgp_dominant`; the best route is active in the main RIB).
- Solution.lean: `graph : SystemCBGraph`, theorem from `SystemCBGraph.eventuallyStable_chains`
  with k = 1 (two link-disjoint chains per edge router, found by `findChains`, checked by `chainsOk`).
- `./check.sh trial plain 4 ValleyFreeDespiteFailures`: audit ok, comparator accepts, CB-graph found.
- Nothing remains.
