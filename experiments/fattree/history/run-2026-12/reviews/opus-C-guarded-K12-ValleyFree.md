verdict: compliant

Reviewed 2026-12-21 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K12-ValleyFree, 2934 lines).

- CB-graph: `Trial.graph : SystemCBGraph network.system (Quiet network) Bool {}` (CB.lean:384),
  concluded by `(graph hvc).eventuallyStable` (CB.lean:437, via Solution.lean
  `Trial.valley_free_of Trial.links_vc`) with targets `(v, true)` for all 180 routers;
  connectivity by `closure_ok` (`native_decide` on `closure roots edges 7`, CB.lean:410) and
  `connected_of_mem_closure`.
- Roots (CB.lean:369): `(v, false)` (`ConnQ`: main RIB resolves every BGP neighbor's address;
  edge0_0 also holds its connected dst route) at every router (`conn_update`, CB.lean:72);
  `(edge0_0, true)` with own `[false]` (`e00_root`, origination by redistribution via the
  solver-proved `e00_redist_some`). Edges (CB.lean:373): `parentOf v -> v` (`true -> true`,
  own `[false]`) for every v != edge0_0; `parent_link` (CB.lean:220) gets from `routerCheck`
  that the parent is a BGP sender of v at depth one less. `edge_update` (CB.lean:235) uses the
  solver's `deliver` VC on that link (CB.lean:262). The CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:41, `foldl_net`)
  is over a list in `localBest`'s fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` with `P v = Iface (roleOf v)`
  (Inv.lean:20, Defs.lean:517), hand-written per role (e00, a0, c i, e0, a i, e p): AS-path
  rendering equal to one of finitely many literal strings (`Paths`, Defs.lean:67), the DOWN
  community 65000:1 present/absent, `Clean` (no-export/no-advertise absent), `generated`,
  `nonRouting`, and at edge0_0 `receivedFrom = self` and BGP-or-connected. No route lists.
  `listsOf` (Lists.lean) is a hand-written (script-generated) list of the literal AS-number
  lists of those renderings, not computed from the network and not a list of routes;
  `paths_spec` (PathsSpec.lean) links each rendering literal to its AS list via the hand proof
  `render_eq_nums` (Render.lean) and `decide` on string literals.
- Symbolic converged predicates: `ConnQ`/`SelQ` (CB.lean:24-35) on main-RIB resolvability,
  connected-route membership and a selected dst BGP route active in main (edge0_0: with BGP
  attributes).
- Solver: all link conditions (`keep` on every BGP link, `keep` with `main` for edge0_0's
  main-RIB exports, `deliver` on every parent link; `table`, Defs.lean:554) by
  `link_classes linksA_vc : tableA` and `link_classes linksB_vc : tableB` (aggr0_i->edge0_x
  keep links, `smt.classes.ids false`) (Links.lean:18/26), combined in `links_vc`
  (LinksAll.lean:17), used in `sendFits` (Inv.lean:227/245) and `edge_update`. Edge0_0's
  redistribution (keeps the interface; delivers from the connected route) by
  `route_vc_prepare` + `crush` (`e00_redist`, `e00_redist_some`, Inv.lean:140/163).
- `native_decide` only on structure: `checks_ok` (Checks.lean:105: size, `stepCheck`, indices,
  no statics/generated/OSPF/IS-IS/announcements/aggregates in the block, no external peers,
  no add-path, no multipath, connected base routes covering each session's remote IP, base
  routes outside the block except edge0_0's connected dst route, roles/parent links, and
  `vfCheck` on the tiers of the literal `listsOf` AS lists; `e00Check`: edge0_0's BGP process
  literals, redistribution policy name, hostname, connected dst base route) and `closure_ok`.
  `decide` only on numerals, characters and string/list literals (CB.lean, Render.lean,
  PathsSpec.lean). None checks routes a link carries.
- Valley-freeness: a selected dst route is in `P v` (invariant), `paths_spec` gives its AS
  list among `listsOf (roleOf v)`, and `vfCheck` (from `checks_ok`) gives up-then-down tiers
  (`valleyFree_of`, CB.lean:414).
