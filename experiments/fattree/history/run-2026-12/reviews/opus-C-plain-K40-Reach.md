verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K40-Reach, 1345 lines).

- CB-graph: `graph H : SystemCBGraph N.system (Quiet N) Bool {}` (Graph.lean:751), concluded by
  `(graph H).eventuallyStable` in `reach_of` (Graph.lean:778-780), instantiated as
  `FatTree.Plain.K40.reach` (Solution.lean:129). Targets `(v, true)` for every router;
  connectivity by `connectedCheck` (library `closure` of roots and edges, 6 rounds,
  `connected_of_mem_closure`) under `native_decide`.
- The CB-graph is the argument: predicates `false` = `QConn` (main RIB resolves the neighbors'
  session addresses; edge0_0 holds its connected route) and `true` = `QRoute` (edge0_0 selects
  its `Orig` route; elsewhere only `Good` routes for dst in `bgpBest` and main, one of them
  active). Roots: `(v,false)` everywhere (`conn_root`), `(edge0_0,true)` with own `[false]`
  (`orig_root`, redistribution of the connected route). Edges: `(u,true) -> (v,true)` with own
  `[false]` over the first link from a neighbor one step closer (`parentLink`, `route_edge`).
  Obligations `inv_update`, `conn_root`, `orig_root`, `route_edge` are the proof (Graph.lean).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:129) is over a
  list, for `localBest_exists` (the fold of `localBest` keeps a route per prefix).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Iface (clsAt N v))`; `Iface`/`Learned`/`Orig`/
  `Conn` written by hand on attributes (protocol, admin 20, metric, weight, local pref 100,
  origin mechanism, no-advertise/no-export absent, `HasOrigin` = path contains edge0_0's AS,
  length >= the class distance, and a literal regex `re1..re4` of shortest paths when equal).
  Classes and distances come from hostnames by a literal table (`clsOf`, `dist`), not from
  routes computed from the network.
- Symbolic converged predicates: `QConn`/`QRoute` stated on attributes (`Good`, `Orig`, `Conn`)
  and the routers' tables.
- Solver: every link (keep within the receiver's interface, incl. edge0_0's main-RIB export of
  its connected route, `Good` from edge0_0) by `link_classes inv40_ok`; delivery of a `Good`
  route on links one step closer by `link_classes del40_ok` (VcK40.lean); selection by
  `dominates_vc` (`dom1..dom5`); edge0_0's redistribution by `route_vc` on its literal config
  (`redist_vc`). Graph.lean only uses these via `H.inv`, `H.del`, `H.dom`, `H.redist`.
- `native_decide` only on structure: `Network.stepCheck` (library policy well-formedness),
  `routersCheck` (index, no OSPF/IS-IS, no announcements/aggregates/generated/conditional
  statics in the block, no external peers or add-path, no multipath, `exportBgpFromBgpRib`,
  base connected/local routes outside the block except edge0_0's connected route, base /31
  connected routes for session addresses, distinct neighbor addresses), `cls_zero` (only
  router 1200 has class 0), snapshot size, `uniqueHost`/hostname bridge, edge0_0's
  `exportBgpFromBgpRib` and redistribution policy names, and `connectedCheck`. One `decide`
  (VcK40.lean) rewrites the `dst` prefix literal. No BGP route or link transfer is computed.
