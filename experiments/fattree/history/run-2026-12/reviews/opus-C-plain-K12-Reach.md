verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K12-Reach, 1339 lines).

- CB-graph: `Trial.G : SystemCBGraph network.system (Quiet network) Nat {}` (Graph.lean),
  concluded by `SystemCBGraph.eventuallyStable`. Roots index 0 (`Conn`) at every router and
  index 1 (`Sel`) at edge0_0 with own [0]; CB-edges 1 -> 1 along `parentLink` (first neighbor
  one hop closer), own [0]. Connectivity `connected_all` by `native_decide` on
  `closure roots edges 7`. No own induction toward stability (Lemmas.lean:65 is a list
  induction about the `localBest` fold).
- Symbolic interfaces: `Inv v = KeepsBlockP block (Iface (dist v))`; `P0` / `Cd d` written by
  hand on attributes (weight, local pref, origin mechanism, communities, AS-path length,
  containsAs 4200000200, regex `reD d` on the rendering when length = d). `dist` is a
  hostname-based literal, not a route list.
- Symbolic converged predicates: `Conn` (neighbor addresses resolvable in main; connected dst
  route at edge0_0) and `Sel` (a BGP dst route selected; all dst routes in main/bgpBest have
  length dist v), stated on attributes and tables.
- Solver: every link condition by `link_classes` — Links0 (all 1728 links, interface kept),
  Links1 (179 tree links deliver a shortest path), Links2 (edge0_0's main-RIB exports).
  Links1 uses the library option `smt.classes.checked`, in which `link_classes` hands the
  regex-language inclusions to `regular` (kernel-checked) and the rest to crush; this is the
  library's own link_classes mode, so within the rules. Selection by `dominates_vc`;
  edge0_0's redistribution by `route_vc_prepare` + `crush` (E00.lean).
- `native_decide` only on structure: network size, processes, sessions (no add-path,
  advertise-inactive, distinct neighbors/addresses), configured connected routes and their
  networks, hostnames, distances/parent existence, edge0_0's process fields, `stepCheck`,
  CB-graph connectivity. No finite route list in the invariant.
