verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K12-ReachDespiteFailures, 1074 lines).

- CB-graph: `Proof.graph : SystemCBGraph network.system (Quiet network) Idx {}` (Main.lean:188),
  concluded by `Proof.graph.eventuallyStable_chains` (Solution.lean:27) with k = 5,
  F = `bothWays network F`, F₀ = F (`hk : F.length ≤ 5`); the non-self/same-link side condition
  at Solution.lean:38-46. Targets `(i, sel)` for every edge router (Graph.lean:45); certificates
  `findChains roots edges 6` (untrusted search) checked by the library's `chainsOk ... 5` under
  `native_decide` (`chains_ok`, Graph.lean:54-56). RF is read off `sel` directly
  (Solution.lean:30-37).
- The CB-graph is the argument: predicates `Q v nh` (main RIB resolves every BGP neighbour's
  address; at edge0_0 also a connected dst route without BGP attributes) and `Q v sel` (a BGP
  dst route in bgpBest), Main.lean:22-27. Roots: `nh` at every router, `sel` at edge0_0 with own
  `[nh]` (Graph.lean:25). Edges: `sel -> sel` with own `[nh]` over every session whose roles
  satisfy `delivers` (E00->A0, A0->C, C->A, A->E, A0->E; Defs.lean:72, Graph.lean:29-38), giving
  6 link-disjoint chains per edge router. `nh_step`, `e00_sel_step`, `edge_sel_step`
  (Main.lean:47, 68, 115) do the per-node work; `edge_sel_step` takes delivery from the solver's
  VC via `link_deliver` (Inv.lean:92).
- Failures: handled only by `eventuallyStable_chains` with the link-disjoint chain certificates.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:109, in
  `localBest_network`) is over the list folded by `localBest`. No recursive theorems.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` (Main.lean:189), `P k = Iface (role k)`
  (Inv.lean:21, Defs.lean:51-66): hand-written attribute predicates per role (empty AS path at
  E00; exact rendering `"4200000200"` at A0; regexes `reC`/`reA` at cores/other aggregations;
  DOWN community 65000:1 absent/present; no NO_ADVERTISE/NO_EXPORT; BGP and not generated; any
  BGP route at other edges). `role` is derived from hostnames; no route lists.
  Converged predicates are on tables (main RIB resolution, bgpBest), not computed routes.
- Solver: every link condition by `link_classes table_vc` (Links.lean:18) over `table`, i.e.
  all BGP links of the network (computed from `network`, structure) plus main-RIB variants of
  edge0_0's links, with `Post` requiring delivery (next hop, in receiver's interface) on
  `delivers` links and keeping within the interface otherwise. edge0_0's origination by
  `route_vc_prepare` + `crush` (`origin_keeps`, `origin_delivers`, Origin.lean:20-54). The
  non-BGP branch of the BGP transfer uses the library's `triple_bgp_none` (Inv.lean:76), and
  non-E00 redistribution of BGP routes the library's `redistribute_bgp` (Inv.lean:144), as in
  earlier C reviews; neither carries a route.
- `native_decide` only on structure (Check.lean:57, 60, 63; Graph.lean:23, 56): index of
  edge0_0, `routerOk` (indices, base/static/generated/OSPF/IS-IS/aggregate prefixes outside the
  block except edge0_0's own connected non-BGP route, no OSPF/IS-IS/announcements/external
  peers, no multipath, session flags no add-path/advertise-inactive, sender != receiver, a
  connected admin-0 route to each neighbour's address, configs = snapshot's, unique hostnames),
  `e00Ok` (role uniqueness, export-from-BGP-RIB, redistribution policy name/existence, connected
  dst route), `stepCheck`, chain certificates. None checks what a link carries. No finite route
  list in the invariant (audit ok).
