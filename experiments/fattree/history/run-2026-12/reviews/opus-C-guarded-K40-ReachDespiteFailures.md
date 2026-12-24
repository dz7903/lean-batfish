verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K40-ReachDespiteFailures, 1129 lines).

- CB-graph: `graph H : SystemCBGraph N.system (Quiet N) Pr {}` (Proof.lean:817), concluded by
  `(graph H).eventuallyStable_chains` in `reach_of_facts` (Proof.lean:846-851) with k = 19,
  instantiated in `FatTree.Guarded.K40.reach_despite_failures` (Solution.lean:105-111).
  Failures handled by the CB-graph: targets `sel` of edge0_0 and every edge router, each with 20
  link-disjoint chains (`chainsFor`, untrusted, one per aggregation router of the pod:
  e0->aggr0_i->core->aggr_p_i->edge), checked by `chainsOk` (`certOk`).
- The CB-graph is the argument: predicates `conn` (main RIB resolves the sessions' remote
  addresses), `orig` (edge0_0's main RIB has its connected route for dst), `sel` (bgpBest has a
  route for dst that the router can pass on: a BGP route at edge0_0, active in main at
  aggregation/core routers) (Proof.lean:462-490). Roots: `conn` everywhere, `orig` and `sel`
  (own `[orig]`) at edge0_0. Edges: `sel -> sel` with own `[conn]`, one per link of
  `deliverTable` (e0->a0, a0->c, c->a, a0->e, a->e) (Proof.lean:758). Obligations
  `conn_update`, `orig_update`, `sel_e0_update`, `sel_edge` are the proof.
- No induction of its own toward stability: no `induction` in the run.
- Symbolic interfaces: `Inv v = KeepsBlockP block (Iface (roleOf N v))`; `Iface` (Ifc.lean)
  written by hand per role on attributes: protocol, admin 20, metric 0, nonRouting, receivedFrom,
  AS-path rendering `""`/`"4200000200"` or literal regexes `reC`/`reA`, DOWN present/absent,
  NO_ADVERTISE/NO_EXPORT absent; edge routers only `isBgpRoute`. Roles by hostname.
- Symbolic converged predicates: `Conn`/`Orig`/`Sel` stated on attributes and tables, the
  interface coming from the invariant.
- Solver: `link_classes fitsT_ok` (every link incl. edge0_0's main-RIB part keeps the receiver's
  interface) and `link_classes deliverT_ok` (chain links deliver a route in the receiver's
  interface with the sender's address as next hop, `Err` false) (Tables.lean); edge0_0's
  redistribution by `route_vc` on its literal configuration (Solution.lean:37-48,
  `config_of_host`). `triple_bgp_none` (library) for routes without BGP attributes, which carry
  nothing.
- `native_decide` only on structure: `stepCheck`, `routerB` on every router (index, no
  OSPF/IS-IS/announcements/external peers/aggregates/multipath/add-path, `exportBgpFromBgpRib`,
  base/static/generated routes outside the block except edge0_0's connected route, connected
  routes to session addresses, roles/tiers, policy names), sizes and hostname bridge, and
  `certOk` (chain certificate). One `decide` on a protocol literal (Proof.lean:532). No BGP
  route or link transfer is computed.
