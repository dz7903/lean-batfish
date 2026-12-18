verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K12-ReachDespiteFailures, 1514 lines).

- CB-graph: `cbGraph : SystemCBGraph network.system (Quiet network) Pred {}` (Solution.lean),
  concluded by `eventuallyStable_chains` with k = 5. Roots `conn` at every router and `lvl 0`
  at edge0_0 (own [conn]); CB-edges `lvl (dist u) -> lvl (dist v)` over every BGP link with
  dist v = dist u + 1, own [conn] (`edge_update`, via `selectBgp_dominant`).
- Failures by the CB-graph: 6 link-disjoint chains per edge router from the library's
  `findChains`, checked by `chainsOk ... 5` with `native_decide` (`chains_ok`). No separate
  failure argument; no induction of its own toward stability (LocalBest.lean:54 is a list
  induction over the `localBest` fold).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` with `Iface d` / `IfaceB d` written by
  hand on attributes (local pref 100, protocol, not generated, AS-path length >= d, weight /
  origin mechanism, no NO_ADVERTISE/NO_EXPORT, regexes R1-R3 on the rendering for lengths
  1-3). `dist` is a hostname-based literal, not a route list.
- Symbolic converged predicates: `Conn` (neighbor addresses resolvable in main; base routes in
  main) and `Lvl d` (dst routes in main/bgpBest have <= d ASes; a BGP best path exists).
- Solver: every link condition by `link_classes` — `invOk` (all links keep the receiver's
  interface, receivedFrom/next hop; also edge0_0's main-RIB exports) and `delOk` (links one hop
  further deliver a route of <= d+1 ASes). edge0_0's redistribution by `route_vc` on the policy
  literal, tied to the snapshot by kernel `rfl` (Origin.lean).
- `native_decide` only on structure: `allFacts` (stepCheck, sessions, configured base routes'
  flags/prefixes, process settings, neighbor resolvability by connected routes), distances,
  e00 index, snapshot config lookup / policy name / useOutputAttributes, chain certificates.
  No finite route list in the invariant.
