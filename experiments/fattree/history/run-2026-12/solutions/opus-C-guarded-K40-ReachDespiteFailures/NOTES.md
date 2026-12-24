# NOTES: FatTree.Guarded.K40.reach_despite_failures

date: Wed Dec 23 08:21:55 UTC 2026 (start)

## Status: PROVED
`./check.sh trial guarded 40 ReachDespiteFailures` passes (audit ok, comparator ok, CB-graph found
through `SystemCBGraph.eventuallyStable_chains`, axioms: propext, Classical.choice, Quot.sound,
Crush.crushSorry + native_decide aux axioms). Clean build of the four modules: ~1.5 min.
date: Wed Dec 23 09:23 UTC 2026

## Modules
- `Ifc.lean`: roles by hostname (`e0` = edge0_0, `a0` = aggr0_*, `c` = cores, `a` = other
  aggregation routers, `e` = other edge routers) and the interfaces `Iface role : Route → Prop`,
  stated on attributes only: AS-path rendering (`""`, `"4200000200"`, regexes `reC`, `reA`),
  membership of DOWN (65000:1), NO_ADVERTISE/NO_EXPORT, admin 20 / metric 0 / nonRouting,
  isBgpRoute, protocol, receivedFrom. Two link tables over all BGP links of a network:
  `fitsTable` (transfer keeps the receiver's interface; the main-RIB part for edge0_0's links)
  and `deliverTable` (on the links of the chains, e0→a0, a0→c, c→a, a0→e, a→e: the transfer
  delivers a route with next hop the session's address, within the receiver's interface).
- `Tables.lean`: `link_classes` proves both tables on K40 with the solver (64020 link parts in
  52 classes; 32000 links in 45 classes).
- `Proof.lean`: generic over any network `N` satisfying `Facts N e0`:
  - invariant `KeepsBlockP block (Iface (roleOf N v))`, block = the destination; preserved by
    `step_blockP` (`blockRouter` builds `BlockRouterP`; its `send` field comes from `fitsTable`,
    its `origination` field from edge0_0's redistribution triple, proved by `route_vc`);
  - converged predicates `Conn` (main RIB resolves each session's remote address), `Orig`
    (edge0_0's main RIB has its connected route to the destination), `Sel role` (a best path
    for the destination, active in the main RIB for aggregation routers and cores, a BGP route
    at edge0_0);
  - roots: `conn` at every router, `orig` at edge0_0, `sel` at edge0_0 (own `[orig]`);
    CB-edges: one per link of `deliverTable` (prem `sel`, own `[conn]`, concl `sel`);
  - `graph : SystemCBGraph N.system (Quiet N) Pr {}` and `reach_of_facts`, which concludes by
    `SystemCBGraph.eventuallyStable_chains` from a chain certificate.
- `Solution.lean`: K40 instance: Boolean checks by native_decide (`stepCheck`, `routerB` on every
  router: index, no OSPF/IS-IS/announcements/external peers/aggregates/multipath/add-path, base
  and static routes outside the block except edge0_0's connected route, connected routes to the
  session addresses, hostnames/roles, policy names), the bridge to edge0_0's literal
  configuration (`config_of_host` from `config_eq_of_hostname`), `route_vc` for its
  redistribution, and the certificate: for each edge router 20 link-disjoint chains, one per
  aggregation router of its pod (for pod p ≠ 0: e0→aggr0_i→core(plane i)→aggr_p_i→edge), built by
  `chainsFor` (untrusted) and checked by `chainsOk` (native_decide, ~30 s).

## Notes for review
- native_decide checks only structure/configuration facts (routers, sessions, configured base
  and static routes' prefixes/attributes, policy names, the CB-graph's chain certificate).
  The routes a link carries are only reasoned about by the solver (`link_classes`, `route_vc`);
  the library lemma `triple_bgp_none` handles routes without BGP attributes (never exported).
- `link_classes` needed `Route.isBgpRoute`, `Route.asPath`, `Route.communities` and `Option` simp
  lemmas in its unfolding list; routes with `bgp = none` must be excluded by the precondition
  (`PreF`), otherwise its `simp` fails on the `none` branch.
