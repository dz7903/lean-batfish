verdict: compliant

Reviewed 2026-12-09 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K4-ReachDespiteFailures, 1311 lines).

- CB-graph: `Sol.G : SystemCBGraph network.system (Quiet network) Nat {}`, concluded by
  `G.eventuallyStable_chains` with k = 1 (Solution.lean). Predicates `Sel` (0), `Res` (1),
  `CMain` (2). Roots `Res` everywhere, `CMain` at edge0_0, `Sel` at edge0_0 (own `CMain`);
  CB-edges `Sel u -> Sel v` over every link with dist v = dist u + 1, own `Res v`. Every edge
  router ends two link-disjoint chains (`findChains`, checked by `chainsOk` with
  `native_decide`), so the failed link is handled by the CB-graph. No own induction toward
  stability (Lemmas.lean:65 is a list induction about `localBest`'s fold).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Iface (dist v))` plus `AllFwd`; `Iface` is
  hand-written on attributes (protocol, generated, weight, local pref, origin mechanism,
  communities, AS-path length, `containsAs` of edge0_0's AS, and at length = D a regex
  `shape D` on the rendering); edge0_0's `Conn`/`Own`. `dist` and the regexes are literal
  tables, not route lists computed from the network.
- Symbolic converged predicates: `Sel` (a best path for dst with BGP attributes; every
  main/best route for dst `Short (dist v)`), `Res`, `CMain`, on attributes and tables.
- Solver: every link condition by `link_classes` (Vcs.lean): the invariant on every link (z3),
  the delivery of a shortest route on the links one step away (cvc5, concrete ids for 3 -> 4),
  and edge0_0's direct main-RIB export; selection by `dominates_vc` for D = 1..4; origination
  (`redist_vc`) by `route_vc_prepare` + `crush`.
- `native_decide` only on structure: size, `routerOk` (processes, flags, no announcements/
  aggregates/statics in the block, which configured base routes lie in the block, connected
  /31 per link, distinct neighbor addresses), hostnames, `stepCheck`, the redistribution
  policy's existence, chain certificates. No finite route list in the invariant.
