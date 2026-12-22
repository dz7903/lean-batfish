verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-open-K12-ReachDespiteFailures, 1059 lines).

- CB-graph: `Trial.G : SystemCBGraph network.system (FatTree.Open network) Pred {}`
  (Solution.lean:24), concluded by `G.eventuallyStable_chains` with k = 5 (Solution.lean:102)
  for targets `(v, .best)` at every edge router (Solution.lean:50). Failures are handled by the
  library's link-disjoint chains: `cert` from `findChains ... 6` (Solution.lean:54), only its
  check `chainsOk roots edges 5` trusted, by `native_decide` (`certs_ok`, Solution.lean:57-59);
  `bothWays F` mapped to `sameLink` (Solution.lean:104-113). Requirement from `best` plus the
  invariant's `BgpIface` regex `reOrigin` (`fromOrigin_of`, Solution.lean:64).
- Roots (Graph.lean:165): `res` (neighbors' session addresses resolve in the main RIB) at every
  router (`res_update`, Graph.lean:194); `orig` (edge0_0's connected dst route in main) at
  edge0_0 (`orig_update`, Graph.lean:225, admin 0 vs 20); `best` at edge0_0 with own `[orig]`
  (`best_root`, Graph.lean:255, via the solver's `redist_e00`). Edges (Graph.lean:169): sender
  `best` -> receiver `best`, own `[res]`, over every BGP link whose roles satisfy `carries`
  (e00->a0, a0->c, c->a, a->e, a0->e0; Iface.lean:118), discharged by `best_edge`
  (Graph.lean:297) from `deliv_links`. The CB-graph is the argument.
- No induction of its own toward stability: no `induction` anywhere; the only recursion is
  `foldl_keeps` (Moves.lean:48), structural over a list of routes in `localBest`'s fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v) ∧ Every (FitsP block (PB v)) bgpBest ∧
  AllFwd` (Inv.lean:29) with `P i = Iface (roleAt i)` (Inv.lean:20), hand-written per role
  (e00, e0, a0, c, a, e; Iface.lean:52-71) on the AS-path rendering (literal "" or regexes
  `reOrigin`/`reA0`/`reC`/`reA`), the `down` community, no-advertise/no-export, `generated`,
  `admin = 20`, `bgp`, protocol. No route lists.
- Symbolic converged predicates (Graph.lean:160): `res` on main-RIB resolvability of the
  sessions' remote IPs; `orig` on a `MainIface` dst route in main; `best` on a dst route in
  `bgpBest`.
- Solver: keep-interface conditions over all BGP links plus edge0_0's main-RIB export links by
  `link_classes inv_links : invTable` (InvLinks.lean:9, used Inv.lean:169-171); delivery with
  next hop on the CB-edge links by `link_classes deliv_links : delivTable` (DelivLinks.lean:9,
  Iface.lean:127); edge0_0's redistribution of a symbolic `MainIface` route by `route_vc` on its
  literal snapshot config (Orig.lean:32, bridged by `config_eq_of_hostname`, Orig.lean:52).
  WAN imports by the library's configuration-only `rejectsNet` and `import_none_of_rejects`
  (Inv.lean:262, 293), as in the other open reviews.
- `native_decide` only on structure: `allRoutersOk_eq` (Facts.lean:42: indices, BGP present,
  no OSPF/IS-IS, statics/generated/local/announced/aggregate prefixes outside the block,
  session flags no-add-path/advertise-inactive, session remote IPs covered by configured base
  routes, in-block base routes only edge0_0's connected route, WAN `rejectsNet`, `fwdRouterB`),
  `stepCheck_eq` (:54), `size_gt`/`configs_size` (:58, :77), `e00Ok_eq` (:75: edge0_0's
  hostname/uniqueness, BGP process literals, redistribution policy name, a configured base
  route for dst), `e00_pol` (Orig.lean:60, policy lookup), `certs_ok`, `reOrigin_parse`
  (Solution.lean:62). Base routes are configuration-derived (connected/local), as accepted in
  the K12 Reach review; none checks routes a link carries or evaluates transfer/import/export.
