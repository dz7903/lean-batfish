verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-open-K4-ValleyFreeDespiteFailures, 1409 lines).

- CB-graph: `Sol.graph : SystemCBGraph network.system (Open network) Pred {}` (Solution.lean:34),
  concluded by `SystemCBGraph.eventuallyStable_chains` with k = 1 and F₀ = F (Solution.lean:102).
  Targets `sel` at the 8 edge routers; two link-disjoint chains each, found by `findChains` and
  checked by `chainsOk` with `native_decide` (Solution.lean:65-68). Failures are handled only by
  the chains; the bothWays/sameLink side condition is proved by hand (Solution.lean:104-116).
- The CB-graph is the argument (CB.lean:26-43): roots `conn` (session addresses resolve) at every
  router, `own` (connected dst route in main RIB) and `sel` from `[own]` at edge0_0; CB-edges
  `sel -> sel` with own `[conn]` over every real BGP link selected by `downB` (Tables.lean:129:
  edge0_0 -> aggr0_*, aggr0_* -> edge0_1 and cores, cores -> aggr of pods 1-3, those aggrs -> their
  edges). The obligations are real update lemmas: `conn_update`, `own_update`, `sel_root`,
  `sel_edge` (CB.lean:99, 116, 194, 247).
- No induction of its own toward stability: the only `induction` (Steps.lean:91, `localBest_net`)
  is over a list in the fold of `localBest`; the recursive theorems `split_eq`, `interc_inj`,
  `mem_interc`, `map_single_inj` (VF.lean:29, 58, 91, 169) are structural recursion on char/word
  lists for the injectivity of AS-path rendering.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v) ∧ AllFwd` (Inv.lean:22); `P` (Iface.lean:27-104)
  is hand-written per router: not generated, no NO_ADVERTISE/NO_EXPORT, AS-path rendering equal to
  one of a few literal strings, and the DOWN community 65000:1 present/absent. No list or set of
  routes computed from the network.
- Symbolic converged predicates: `conn`, `own`, `sel` are stated on the main RIB / bgpBest and on
  route attributes (CB.lean:26-30).
- Solver: every BGP link by `link_classes` (Tables.lean:163-176): `keepVc` (all links, transfer stays
  in the receiver's interface), `mainVc` (edge0_0's direct main-RIB export), `deliverVc` (the
  `downB` links, Err = False: a route of the sender's interface gets through with next hop = session
  remote IP). Redistribution at edge0_0 (`orig12_keep`, `orig12_deliver`) and the WAN import at the
  cores (`wan_none`) by `route_vc_prepare` + `crush` (Vcs.lean:199, 212, 226). One trivial branch
  (a route without BGP attributes over the BGP-RIB export) uses the library lemma
  `triple_bgp_none` (Inv.lean:144), as in the plain/Reach precedent; it carries no route.
- `native_decide` only on structure (Facts.lean:14, 16, 21, 34, 36, 59, 67; CB.lean:66, 81;
  Solution.lean:68, 72, 74; VF.lean:269): size, indices, hostnames (`cfg_eq`), `stepCheck`,
  `fwdRouterB`, `structB` (no IGP/statics/generated/aggregates/announcements, session flags, WAN
  import policy name, dst base routes only at edge0_0 and connected), the neighbors' connected /31s,
  edge0_0's connected dst route (admin 0, metric 0), tiers of edge routers, `dst`, chain
  certificates, and `paths_ok`, which parses the literal rendering strings of the interfaces and
  checks their tiers are up-then-down. None decides a route a link carries. Audit ok; axioms include
  `Crush.crushSorry`.
