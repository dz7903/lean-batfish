verdict: compliant

Reviewed 2026-12-19 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K12-ReachDespiteFailures, 1187 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` with k = 5 (Solution.lean), on
  `Trial.G : SystemCBGraph network.system (Quiet network) Idx {}`; the failed links
  (`bothWays network F`) are handled by the chains through `sameLink`, with 6 link-disjoint
  chains per edge router (`chainsChk`, certificates from `findChains`, checked by `chainsOk`).
- The CB-graph is the argument: roots `conn` (neighbors' addresses resolve) at every router,
  `orig` and `has` (own `[orig]`) at edge0_0; CB-edges `has -> has` (own `[conn]`) along every
  link of the valley-free paths (`delivers`: e00->aggr0, aggr0->edge, aggr0->core, core->aggrP,
  aggrP->edge). The obligations are `step_of`, `root_conn`, `root_orig`, `root_has`, `edge_has`
  (Proof.lean); the targets are `(v, has)` for every edge router.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:106,
  `localBest_net`) is over a list in the fold of `localBest`.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (PI v) ∧ AllFwd`, with `PI = Iface (role v)`
  written by hand per role as predicates on attributes (DOWN community, no-advertise/no-export,
  AS-path renderings as literal strings, regex `reAggrP`, isBgpRoute, nonRouting, protocol,
  receivedFrom). Roles come from hostnames, not from routes computed from the network.
- Symbolic converged predicates: `conn`, `orig`, `has` are stated on the main RIB / bgpBest
  tables and route attributes.
- Solver: every BGP link condition (1728 links plus edge0_0's 6 main-RIB export links; keep:
  stays within `Recv` of the receiver; deliver: gives a route in the receiver's interface with
  the sender as next hop) by `link_classes` (Links.lean); edge0_0's origination by `route_vc` /
  `route_vc_prepare` + `crush` (Origin.lean, `origin_keep`, `origin_deliver`).
- `native_decide` only on structure (Facts.lean: `structChk`, `chainsChk`): sizes, hostnames
  and roles, no OSPF/IS-IS, configured static/generated/aggregate/local routes outside the
  destination, edge0_0's configured connected route, the neighbors' connected /31s, session
  flags, edge0_0's BGP process literals, `stepCheck`, and the chain certificates. No fact about
  the routes a link carries is decided; no finite route list in the invariant.
