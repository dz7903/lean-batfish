verdict: compliant

Reviewed 2026-12-24 against RULES-b.md (runs/opus-B-plain-K40-ValleyFreeDespiteFailures, 1567 lines).

- Eventual stability by `G.eventuallyStable_chains` (Main.lean:58, in `vf_generic`, applied in
  Solution.lean:35) on `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:55),
  targets `(v, q)` for every edge router; the 19 failed links are handled by the CB-graph:
  one chain per neighbor one hop closer to edge0_0, continued greedily (`cert`, `pathTo`,
  Main.lean:25-37, untrusted), checked link-disjoint by `chainsOk` with k = 19
  (`chainsCheck`, `native_decide`), failed links matched to `F` via `sameLink`.
- The CB-graph is the argument: predicates `m` (main resolves the remote IPs of all sessions;
  edge0_0 has a dst route in main) and `q` (a dst best route exists and every dst best route
  has AS-path length dist v) (`Q`, Defs.lean:87). Roots (`rootsOf`, Graph.lean:22): `q` at
  edge0_0 with own `[m]` (`root_q`), `m` at every router (`root_m`). Edges (`edgesOf`,
  Graph.lean:34): `q u -> q v` with own `[m]` over every session with dist u + 1 = dist v
  (`edge_q`, using `prefCmp_shorter`). The requirement follows from `q` plus `Good.canon`
  (`requirement_of`, `valleyFree_of`).
- No induction of its own toward stability: the only `induction` (Liveness.lean:25) is over a
  folded list in `localBest_network`; `dist` is read off the AS number (`dAs`), `canonD` is a
  fixed label list per distance, and `pathTo` is fuelled recursion that only builds the
  certificate that `chainsOk` checks.
- Invariant `Inv` (Defs.lean:80): `AllFwd`; every dst best route is `Good` (BGP, not
  generated, no communities, length >= dist v, `Canonical` labels at length dist v, empty path
  at edge0_0 and containing edge0_0's AS elsewhere); main dst routes are base routes at
  edge0_0 and BGP routes elsewhere. Proved by hand (`inv_update`, Invariant.lean).
  `native_decide` checks `netCheck` (per-router/per-session facts), `stepCheck`, the origin's
  index and `chainsCheck`.
