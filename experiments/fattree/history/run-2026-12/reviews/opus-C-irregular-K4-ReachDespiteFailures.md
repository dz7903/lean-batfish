verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K4-ReachDespiteFailures, 1046 lines).

- CB-graph: `Sol.cbGraph : SystemCBGraph network.system (Quiet network) Ix {}` (Solution.lean:26),
  concluded by `cbGraph.eventuallyStable_chains` (Solution.lean:80) with k = 1,
  F = `bothWays network F`, F₀ = F (`hk : F.length ≤ 1`); the non-self/same-link side condition
  at Solution.lean:90-96. Targets `(i, sel)` for every edge router; certificates `findChains`
  (untrusted search) checked by the library's `chainsOk ... 1` under `native_decide`
  (Solution.lean:61-64). RF is read off `sel` directly (Solution.lean:83-89).
- The CB-graph is the argument: predicates `conn` (main RIB resolves the addresses of the
  neighbours that must deliver; at edge0_0 also its connected dst route) and `sel` (a BGP dst
  route in bgpBest), Graph.lean:29-40. Roots: `conn` at every router, `sel` at edge0_0 with own
  `[conn]` (Graph.lean:42). Edges: `sel -> sel` with own `[conn]` over every session whose roles
  satisfy `delivers` (origin->aggr0, aggr0->core/edge, core->aggr of its side, aggr->edge;
  Defs.lean:81, Graph.lean:47), which yields the two link-disjoint chains per edge router.
  `root_conn`, `root_sel`, `edge_sel` (Graph.lean:121, 179, 203) do the per-node work;
  `edge_sel` takes delivery from the solver's VC (`vc`, the `deliver` label's post).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:59,
  `foldl_networks`) is over the list folded by `localBest`. No recursive theorems.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` (Graph.lean:25), `P = Iface (roleOf v)`
  (Defs.lean:57-71): hand-written attribute predicates per role (BGP and not generated,
  exact AS-path renderings `pathL`/`pathR` with the pod-AS prefixes, the DOWN community
  65000:1 present/absent, no NO_ADVERTISE/NO_EXPORT; edge0_0 non-BGP or an empty-path BGP
  route; any BGP route for the other edges). `roleOf` is an index table; no route lists.
  Converged predicates are on tables (main RIB resolution, bgpBest), not computed routes.
- Solver: every link condition by `link_classes links_ok` (Links.lean:9) over `table`, which
  is all BGP links of the network (computed from `network`, i.e. structure) plus main-RIB
  variants of edge0_0's links, with the `deliver` flag on CB-edge links (66 conditions,
  35 classes per NOTES). edge0_0's origination by `route_vc_prepare` + `crush`
  (`redist_fits`, `redist_delivers`, Origin.lean:61-83). The non-BGP branch of the BGP
  transfer uses the library's `triple_bgp_none` (Invariant.lean:135), as in earlier C reviews.
- `native_decide` only on structure (Facts.lean:18-87, Origin.lean:41, Solution.lean:23,63):
  size, indices, `stepCheck`, base/static/generated/OSPF/IS-IS/announcement/aggregate prefixes
  outside the block except edge0_0's connected dst route (admin/metric 0), no OSPF/IS-IS/
  external peers, session flags (no add-path, advertise-inactive, no self sessions, a
  connected /31 to each delivering neighbour), edge0_0's hostname/redistribution policy name,
  edge distinctness, chain certificates. edge0_0's policy is a literal tied by `rfl`
  (`find_12`). None checks what a link carries. No finite route list (audit ok).
