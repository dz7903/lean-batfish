verdict: compliant

Reviewed 2026-12-09 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K4-ValleyFreeDespiteFailures, 1473 lines).

- CB-graph: `Sol.graph : SystemCBGraph network.system (Quiet network) Bool {}` (Graph.lean:54),
  concluded by `graph.eventuallyStable_chains` with k = 1 (Solution.lean:70). Predicates `Base`
  (false: the configured base routes are in the main RIB) and `Conv` (true: every main/best route
  for dst has AS-path length `dist v`, and a best path for dst is selected, self-originated or
  active). Roots `Base` everywhere and `Conv` at edge0_0 (own `Base`, `origin_conv`,
  Conv.lean:261); CB-edges `Conv u -> Conv v` over every BGP link with dist v = dist u + 1, own
  `Base v` (`edge_conv`, Conv.lean:74). Every edge router's `Conv` ends two link-disjoint chains
  (`findChains`, checked by `chainsOk` with `native_decide`, Solution.lean:31), so the failed
  link is handled by the CB-graph. No own induction toward stability (Lemmas.lean:135 is a list
  induction about `localBest`'s fold; Render.lean:22 and :119 are list recursion/induction for
  `render_inv`).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` (Inv.lean:156); `P` is hand-written on
  attributes (Defs.lean:98-114): for v != edge0_0 `Learned` (protocol, generated, routing,
  weight, local pref, origin mechanism, communities, `containsAs` of edge0_0's AS, length >=
  `dist v`, and at length = `dist v` the rendering is one of the literal strings `Short v` and
  `NoFar` (`containsAs` false for a literal list of far AS numbers)); for edge0_0 `Origin` (empty
  rendering, no BGP attributes or received from self). `dist`, `Short`, `farAs` are literal
  tables of distances, AS-path renderings and AS numbers, not route lists computed from the
  network; `Short` plays the role of the regexes in the ValleyFree solution.
- Symbolic converged predicates: `Base` (the router's configured base routes in `mainRib`) and
  `Conv` (`ShortD` on main/best, a selected BGP route for dst), on attributes and tables
  (Conv.lean:19-25).
- Solver: every link condition by `link_classes`: `inv_vc` (VcInv.lean:31) keeps the interfaces
  on every BGP link plus edge0_0's direct main-RIB export (also giving length `dist v` there);
  `carry_vc` (VcCarry.lean:28) delivers a shortest route of u as a shortest route of v with u's
  next hop on the 32 links one step away. Other candidates at v are in `P v` by `inv_vc`, and
  only u's are shortest by `ip_distinct` (configuration). Origination at edge0_0 by `route_vc`
  (`orig_fits`, `orig_some`, VcOrigin.lean); selection by `dominates_vc` (`dominates_short`,
  Lemmas.lean:84).
- Valley-freeness (Final.lean:78-104): a selected route at an edge router is in `P` and
  shortest, so its rendering is one of the literal strings of `Short v`; `render_inv` (a Lean
  proof, Render.lean:87) recovers the AS path, and `native_decide` checks that each literal string
  parses and its AS numbers map to up-then-down tiers (`vfCheck`). These are facts about literal
  AS numbers, not about the routes a link carries, as accepted in the ValleyFree review.
- Other `native_decide`: size, `stepCheck`, indices, configs = snapshot configs, processes,
  sessions (sender range, no self links, no add-path, peers' generated routes outside the
  block), no aggregates/multipath, prefix checks of statics/generated/OSPF/IS-IS tables, base
  routes outside the block except edge0_0's (no BGP attributes, not generated), base routes'
  admin/metric/routing flags, distinct neighbor addresses, a connected route covering each
  neighbor address, edge0_0's connected route for dst, edge0_0's process and policy names
  (Facts.lean); edge routers' indices by tier and edge0_0's own tier (Final.lean:70, :75); chain
  certificates. `decide` only on character/string literals (Render.lean) and `r12`'s bound. No
  finite route list in the invariant.
