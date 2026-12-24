verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K40-ValleyFree, 1851 lines).

- CB-graph: `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:80), concluded by
  `(graph ...).eventuallyStable` in `eventuallyStable_edgeValleyFree` (Graph.lean:158-162),
  instantiated as `FatTree.Plain.K40.valley_free` (Solution.lean:18-22). Targets `(v, route)`
  for every router; valley-freeness of an edge router's selection follows from `RouteQ` and
  `Short` (Valley.lean).
- The CB-graph is the argument: predicates `conn` (`ConnQ`: main RIB is a `mainRib`, has a
  connected route covering each BGP neighbor's address, and at edge0_0 its connected dst route)
  and `route` (`RouteQ`: a sendable BGP dst route in `bgpBest`, every dst route in best/main is
  `Short`). Roots: `conn` everywhere (`conn_update`), `route` at edge0_0 with own `[conn]`
  (`Root.lean: root_update`). Edges: `route -> route` with own `[conn]` over each router's
  `parentLink` (`Edge.lean: edge_update`).
- No induction of its own toward stability: `route_connected` (Graph.lean:116) is an induction
  over the kind's distance that only builds the `Connected` witness of each target (the
  connectivity premise of `eventuallyStable`); it says nothing about states or time. The other
  induction (Local.lean:60) is over a list, for `localBest`.
- Symbolic interfaces: `Inv v = KeepsBlockP block (Pv N v)` with `Pv = Intf (kindAt N v)`;
  `Intf`/`Short`/`Base`/`OriginRoute` written by hand on attributes (protocol, flags, weight 0,
  local pref 100, learned, no NO_ADVERTISE/NO_EXPORT, `containsAs` edge0_0's AS, a literal
  shortest-path regex with length d, or length >= d+2). Kinds from hostnames (`kindOf`).
- Symbolic converged predicates: `ConnQ`/`RouteQ` (Conn.lean:24-38) on attributes and the
  routers' tables; the configured connected routes are referenced only through the attribute
  test `covers`/`connectedDst`.
- Solver: every link by one `link_classes` table (K40Links.lean, 17 classes): invariant on
  every link (incl. edge0_0's main-RIB export) and delivery of a `Short` route on each parent
  link. Selection by `dominates_vc` (Dominance.lean); edge0_0's redistribution by
  `route_vc_prepare`/`route_vc` + `crush` (K40Origin.lean); splitting a shortest rendering into
  ASes by `crush` (Valley.lean).
- `native_decide` only on structure: `netCheck` (`stepCheck`, no OSPF/IS-IS, statics/generated/
  aggregates/announcements outside the block, no add-path/multipath, export from BGP RIB,
  configured connected routes covering neighbor addresses, distinct neighbors), `e0Check`
  (edge0_0's configured connected dst route), `parentCheck` (topology), edge0_0's index/
  hostname/policy names, regex-language inclusions (`Cre.incl`, `mem_of_find`), and
  `TierFacts` (tiers of AS numbers). No BGP route or link transfer is computed.
