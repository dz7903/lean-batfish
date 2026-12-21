verdict: compliant

Reviewed 2026-12-21 against RULES-b.md and RULES-c.md (runs/opus-C-open-K12-Reach, 1125 lines).

- CB-graph: `Trial.G : SystemCBGraph network.system (Open network) Pred {}` (Final.lean:30),
  concluded by `G.eventuallyStable` (Final.lean:72) with targets `(v, .sel)` for every router;
  connectivity by `native_decide` on `closure roots edges 8` (Final.lean:58, `closure_ok`).
  The requirement follows from `sel` plus the invariant (`fromOrigin_of_iface`, Final.lean:21).
- Roots (Graph.lean:46): `conn` (neighbors' addresses resolve in the main RIB) at every router
  (`conn_update`); `orig` (routing dst route in main RIB) at edge0_0 (`orig_update`); `sel` at
  edge0_0 with own `[orig]` (`sel_root`, Proof.lean:16, via the solver's `origDeliver`).
  Edges (Graph.lean:50): sender `sel` -> receiver `sel`, own `[conn]`, over every BGP link whose
  roles satisfy `deliverRoles` (e00->a0, a0->edge, a0->core, core->aggr, aggr->edge), discharged
  by `edge_step` (Proof.lean:82) using `linksOk`'s deliver post on that link (Proof.lean:98).
  The CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:27, `foldl_keeps`)
  is over a list of routes in `localBest`'s fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (PI v) ∧ AllFwd` (Inv.lean:28) with
  `PI i = Iface (roleOf i)` (Inv.lean:21), hand-written per role (e00, edge, a0, aggr, core;
  Defs.lean:63) as predicates on AS-path rendering (literal or regexes `reCore`/`reAggr`/`reOrig`),
  the `down` community, no-advertise/no-export, `generated`, `nonRouting`, `bgp.isSome`,
  `receivedFrom`, protocol. No route lists.
- Symbolic converged predicates (Graph.lean:34): `conn` on main-RIB resolvability; `orig` on a
  routing dst route in the main RIB; `sel` on a best BGP dst route that is active or
  self-originated with `exportBgpFromBgpRib`.
- Solver: all link conditions over the 864 sessions plus edge0_0's main-RIB export links (keep
  interface + BGP; deliver with next hop on CB-edge links) by `link_classes linksOk : table`
  (Links.lean:11, 24 classes); edge0_0's redistribution by `route_vc_prepare`+`crush`
  (`origKeep`, Orig.lean:42-48) and `route_vc` (`origDeliver`, Orig.lean:63) on the literal config.
- WAN (`Open` inputs): the cores' external sessions import no dst route by the library's
  `rejectsNet` (configuration-only check on the import policy, Checks.lean:51) and
  `import_none_of_rejects` (Graph.lean:115). Within the rules, as in the K4 open reviews.
- `native_decide` only on structure: `allCheck_ok` (Checks.lean:70: `stepCheck`, indices, no
  OSPF/IS-IS/conditional statics/generated routes, `fwdRouterB`, local/announced/aggregate
  prefixes outside the block, no multipath/add-path, session /31s are configured base routes,
  in-block base routes only edge0_0's connected route, edge0_0's hostname/uniqueness/BGP
  process/redistribution policy, WAN `rejectsNet`), `closure_ok`, `parse_orig` (Final.lean:16).
  None checks routes a link carries.
