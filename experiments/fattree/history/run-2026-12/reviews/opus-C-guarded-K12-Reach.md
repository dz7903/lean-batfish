verdict: compliant

Reviewed 2026-12-19 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K12-Reach, 1085 lines).

- CB-graph: `Proof.G : SystemCBGraph network.system (Quiet network) Bool {}`, concluded by
  `G.eventuallyStable` (Solution.lean) with targets `(v, true)` for every router; connectivity
  by `native_decide` on `closure roots edges 8` (`targets_closed`).
- Roots: `(v, false)` (*conn*: neighbors' addresses resolve, base routes in main RIB) at every
  router (`conn_root`); `(edge0_0, true)` with own `[false]` (`sel_root`, origination by
  redistribution). Edges: sender *sel* -> receiver *sel*, own `[conn]`, over every BGP link whose
  roles satisfy `delivers` (e00->a0, a0->c, c->a, a->e, a0->e), discharged by `sel_edge`, which
  uses the solver's `deliver` VC on that link. The CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:60, `foldl_nets`)
  is over a list in `localBest`'s fold.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` with `P = iface (roleOf v)`, hand-written
  per role (e00, e, a0, a, c) as predicates on AS-path rendering (literal or regexes
  `reCore`/`reAggr`), the `down` community, no-advertise/no-export, `nonRouting`,
  `isBgpRoute`, `receivedFrom`. No route lists.
- Symbolic converged predicates: `Q v false` on main-RIB resolvability and base-route
  membership; `Q v true` on a best BGP route for dst that is active or self-originated.
- Solver: all 2598 link conditions (`keep`, `keepMain` for edge0_0's main-RIB exports,
  `deliver` on CB-edge links) by `link_classes table_vc` (41 classes, Links.lean); edge0_0's
  redistribution (keeps the interface; originates from the connected route) by
  `route_vc_prepare`+`crush` / `route_vc` (Origin.lean).
- `native_decide` only on structure: `structOk` (indices, hostnames, no OSPF/IS-IS/statics/
  aggregates/external peers, no add-path/multipath, export from BGP RIB, a connected base route
  covering each session's remote IP, edge0_0's connected 10.0.0.0/24 and redistribution policy
  name; base routes are configuration-derived connected routes, not propagated ones),
  `pol00_isSome`, `stepCheck`, `targets_closed`. None checks routes a link carries.
