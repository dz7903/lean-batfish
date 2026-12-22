verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-open-K12-ValleyFree, 2076 lines).

- CB-graph: `Trial.G : SystemCBGraph network.system (FatTree.Open network) Idx {}` (Graph.lean:271),
  concluded by `G.eventuallyStable` (Graph.lean:329) with targets `(v, true)` (`Sel`) for all 180
  routers. Connectivity comes from `targets_closure` (`native_decide` on `closure roots edges 7`,
  Graph.lean:296) and `connected_of_mem_closure`. Valley-freeness then follows from the invariant:
  every best dst route is in `P i` (Graph.lean:335), so its rendering is in `pathsOf i`
  (`valleyFree_of`, Valley.lean:58).
- Roots (Graph.lean:46): `(v, false)` (`Conn`: the main RIB resolves every BGP neighbor's address
  and holds the router's configured dst routes) at every router (`root_conn`, Graph.lean:76).
  `(edge0_0, true)` has own `[false]` (`root_sel`, Graph.lean:108), proved by redistributing its
  connected route (solver `e00_redistribute_some`) and by `bgpCandidates_fits`. Edges
  (Graph.lean:50): sender `sel` -> receiver `sel` with own `[false]` over every BGP link with
  `carries` (e00->aggr0, aggr0->core, aggr0->edge0_x, core->aggr p, aggr p->edge p;
  Roles.lean:127). `edge_sel` (Graph.lean:192) discharges them with the solver's `delivOk` for
  that link (Graph.lean:216). The CB-graph is the argument.
- No induction of its own toward stability. The only `induction` (Lemmas.lean:106) is over a
  route list in `localBest`'s fold. `render_inj` (Paths.lean) is about strings and AS paths. None
  is over time, routers or distances.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` with `P v = IfaceSem (ifaceOf v)`
  (Roles.lean:124). `IfaceSem`/`ifaceOf` (Roles.lean:87-113) are written by hand per role. They
  constrain `generated`, `bgp.isSome`, the AS-path rendering being one of finitely many literal
  strings (`s6`/`S6`/`SA`/`SE`, built from AS-number formulas, Roles.lean:52-74), DOWN 65000:1
  present/absent, and no-export/no-advertise. These are not route lists or membership in routes
  computed from the network, the same pattern as the accepted guarded K12 trial.
- Symbolic converged predicates: `Conn`/`Sel` (Graph.lean:33-38) are stated on main-RIB
  resolvability, configured base routes in `x.main`, and a `bgpBest` dst route in `delivPre v`.
  No computed route lists.
- Solver: `link_classes keepOk : keepTable` (KeepProof.lean:11, 174 classes) covers every directed
  link, plus main-RIB exports from edge senders (Links.lean:206-219): the sender's `preOf` maps
  into the receiver's `postOf`. `link_classes delivOk : delivTable` (DelivProof.lean:11,
  72 classes) shows that on every `carries` link some route arrives with the sender as next hop.
  Edge0_0's redistribution uses `route_vc` (`e00_redistribute`, Local.lean:33) and
  `route_vc_prepare`+`crush` (Local.lean:50-52). The 36 cores' WAN imports reject dst by
  `route_vc` (Local.lean:65-520).
- `native_decide` checks only structure (Facts.lean:68-165): indices, no OSPF/IS-IS, add-path off
  and advertise-inactive on, block-free statics/generated/announced/aggregate routes,
  distance-0 connected /31 base routes per session, and edge0_0 as the only in-block base route
  (connected, non-BGP). It also checks edge0_0's process, policy name and hostnames, `ifaceSub`
  inclusions and `carries`/`postOf` label consistency (`linkFacts`), the WAN session identity
  (`wanFacts`), `stepCheck`, and `targets_closure`. `vf_ok` (Valley.lean:56) parses the literal
  interface strings and checks topology tiers up-then-down. `decide` is used only on numerals,
  characters and interface tags. None evaluates transfer/import/export on routes.
