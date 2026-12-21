verdict: compliant

Reviewed 2026-12-21 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K12-ValleyFreeDespiteFailures, 1592 lines).

- Eventual stability: `(G hvc).eventuallyStable_chains` with 5 failures (Final.lean:97-102), on
  `G : SystemCBGraph network.system (Quiet network) Idx {}` (Final.lean:41). Targets are
  `(v, best)` for every edge router (tier 0, Graph.lean:86). Each target needs 6 link-disjoint
  chains: `certN` = untrusted `findChains`, checked by `chainsOk ... 5` in `graphOk`
  (`native_decide`, Graph.lean:111). Failures go only through the chains (`failed_links`,
  Final.lean:72).
- The CB-graph is the argument. Roots: `(v, conn)` at every router (main RIB is a `mainRib` and
  holds the distance-0 base routes), and `(edge0_0, best)` with own `[conn]` (Graph.lean:69).
  `origin_update` proves the latter from the solver's `origin_originates`. CB-edges: `best -> best`
  with own `[conn]` over every BGP link whose role label satisfies `deliverB` (origin->aggr0,
  aggr0->edge0, aggr0->core, core->aggrP, aggrP->edgeP; Graph.lean:39, 74). `edge_update`
  (CB.lean:100) discharges them using the solver's delivery VC for that link (CB.lean:142-143).
- No induction of its own toward stability. `induction` appears at Step.lean:66 (list fold in
  `localBest_network`) and VF.lean:38 (`mapM` over a reversed AS list in `pathTiers_eq`).
  Structural recursion appears in `eq_of_render` (Parse.lean:112, over the AS list and rendering)
  and `valleyFree_of_anyEq` (VF.lean:66, over a string list). None of these is about time,
  routers or distances.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v.val)` (Final.lean:43), with
  `P v = Iface (roleOf v)` (Graph.lean:28). `Iface` (Iface.lean:118-129) is written by hand per
  role. It constrains the AS-path rendering (`AnyEq` against literal strings: `coreStrs`,
  `aggrPStrs`, `edgePStrs`, `edge0Strs`), the `down` community 65000:1, no-advertise/no-export,
  `nonRouting`, `generated`, `bgp.isSome`, and at the origin `receivedFrom = self` or a connected
  non-BGP route. The literal strings are AS paths written into the predicate, the same pattern as
  the accepted K4 trial. They are not route lists or membership in computed routes.
- Symbolic converged predicates: `QN` (Graph.lean:59-63) is stated on the main RIB (base routes
  of the configuration are in `x.main`) and on a `bgpBest` route for dst that is active (or, at
  edge0_0, not connected). No computed route lists.
- Solver: `link_classes tableVc : table` (Links.lean:19) covers all 1734 link conditions (every
  BGP link plus edge0_0's main-RIB exports). Each keeps the sender's `Iface` within the
  receiver's, with next hop = the sender's address and protocol bgp. On `Deliver` labels it also
  requires that some route is delivered (`Post none = ¬ Deliver`, Table.lean:33). This uses 643
  classes. Edge0_0's redistribution is proved by `route_vc` (`origin_redistribute`,
  `origin_originates`, Origin.lean:27/43).
- `native_decide` checks only structure: `size_eq` (Checks.lean:19); `routersOk` (no OSPF/IS-IS,
  announcements, external peers, aggregates, multipath or add-path, block-free
  statics/generated/local routes, a distance-0 connected /31 base route for each session's
  remote IP, edge0_0's block base route connected/non-BGP); `originOk` (redistribution policy
  name, export from BGP RIB, the connected dst base route, role map); `configsOk` (hostnames);
  `stepCheck`; `graphOk` (chain certificates, `edge_ne`); `allStrsOk` (VF.lean:105: the literal
  role strings parse to ASN lists whose tiers from the topology go up then down). Base routes are
  configuration-derived connected routes. The valley-free check evaluates only literals and the
  tier map. `decide` is used only on numerals/characters (Checks.lean:21/26, Parse.lean,
  CB.lean:175). None checks routes a link carries.
