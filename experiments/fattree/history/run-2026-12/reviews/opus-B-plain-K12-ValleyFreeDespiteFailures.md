verdict: compliant

Reviewed 2026-12-19 against RULES-b.md (runs/opus-B-plain-K12-ValleyFreeDespiteFailures, 2099 lines).

- Eventual stability is concluded by `Sol.cbGraph.eventuallyStable_chains` with k = 5
  (Solution.lean), on a `SystemCBGraph network.system (Quiet network) Pred {}` with targets
  `(v, best)` for every edge router. The failed links `bothWays F` are handled by the CB-graph:
  six link-disjoint chains per edge router (`Graph.cert`), checked by `chainsOk` with
  `native_decide` (`cert_ok`), and matched to `F` by `sameLink` (`bothWays_ok`).
- The CB-graph is the argument: roots are `conn` (c0 in the main RIB) at edge0_0, `best` at
  edge0_0 (own [conn]), and `res u` (neighbor address resolves) for every BGP link; edges are
  `best` at u -> `best` at v (own [res u]) for every link u->v with depth(v) = depth(u)+1 in the
  location tree O-A0-{E0,C}-A1-E1. The obligations are real lemmas (`root_conn`, `root_best`,
  `root_res`, `edge_best`, the last by BGP dominance: equal weight/LP/protocol, shorter AS path wins).
  The requirement is read off `Q best` (AS-path length <= depth) plus the invariant.
- No induction of its own toward stability: the `induction`s are over statement lists and policy
  fuel in the `process_admin` frame proof (PathFrame.lean:45, 51, 158) and over a route list in a
  fold (Semantics.lean:269). The other `native_decide`s are finite facts (`stepCheck`, `allOk`,
  `asOf_o`, `canonCheck` over location lists of length <= 4).
- Invariant `Inv`: every dst route in bgp/bgpBest is `Good` (at edge0_0 one of the computed
  `origins`; elsewhere its AS path maps to a walk of locations from O to the router, with fixed
  weight/LP/communities/protocol/origin), and edge0_0's main-RIB dst routes are c0; kept by
  `inv_update`. RULES-b.md leaves this free.
