verdict: compliant

Reviewed 2026-12-09 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K4-Reach, 1399 lines).

- CB-graph: `Sol.cbGraph : SystemCBGraph network.system (Quiet network) Bool {}`, concluded by
  `SystemCBGraph.eventuallyStable` (Solution.lean). Roots `false` everywhere and `true` at
  edge0_0; CB-edges `true -> true` over every link w -> v with dist v = dist w + 1. No own
  induction toward stability (Model.lean:63 is a list induction about `localBest`).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (Intf v)`; `Intf` is written by hand as
  predicates on attributes (protocol, local pref, communities, AS path containing edge0_0's AS,
  and per role a regex `reOf v` with length `dist v`, or a longer path). `dist` and `reOf` are
  literal tables per router, not lists of routes computed from the network.
- Symbolic converged predicates: `QB` (selects a shortest path, which is active; all best/main
  routes for dst are shortest) stated on attributes and tables.
- Solver: all link conditions by `link_classes` (Keep.lean, 98 links), selection by
  `dominates_vc`, origination by `route_vc_prepare` + `crush`. One trivial branch (a route with
  no BGP attributes over the BGP export, which exports nothing) uses the library lemma
  `triple_bgp_none` instead of the solver; it carries no route, so this is within the rules.
- `native_decide` only on structure: sizes, indices, hostnames, empty IGP/static/aggregate
  parts, prefixes of local announcements outside the destination, connected /31s of the
  neighbors, distinct neighbor addresses, `stepCheck`, CB-graph connectivity. No finite route
  list in the invariant (the audit also checks this).
