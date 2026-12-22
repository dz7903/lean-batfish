verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K20-ValleyFreeDespiteFailures, 1833 lines).

- Eventual stability by `G.eventuallyStable_chains` (Solution.lean:67) with k = 9 on
  `G : SystemCBGraph network.system (Quiet network) Pr {}` (Graph.lean:98), targets `(v, best)`
  at every edge router. Failures handled by the CB-graph: chain certificates from `findChains`
  (untrusted) checked by `chainsOk ... 9` under `native_decide` (`chains_check`, Graph.lean:63);
  each edge router outside pod 0 and each edge0_x has 10 link-disjoint chains (one per aggr0_j),
  edge0_0's target is a root. `bothWays F` is matched to `F` via `sameLink` (Solution.lean:71-81).
- The CB-graph is the argument: predicates `conn` (neighbors' session addresses resolve), `orig`
  (edge0_0's connected dst route in main) and `best` (edge0_0: own route selected; others: an
  active best path and every dst route in main/best paths of AS-path length d). Roots: `conn`
  everywhere, `orig` and `best` (own `[orig]`) at edge0_0. Edges: `best u -> best v` with own
  `[conn]` over every BGP link labeled `up` (e00->a0, a0->c, a0->e0, c->a, a->e). Obligations
  `root_conn`, `root_orig`, `root_best_e00` (Roots/Best.lean), `edge_best` (Edge.lean:179).
- No induction anywhere in the run.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v) ∧ AllFwd` (Inv.lean:27); `Iface`/`IfaceB`/
  `Learned` written by hand on attributes (protocol, weight 0, local pref 100, origin mechanism,
  no-advertise/no-export absent, path contains AS 4200000200, AS-path length ≥ d and, at = d,
  the rendering matches a literal per-role regex); edge0_0 holds only its connected route and its
  own empty-path route. Converged predicates on attributes and tables. Kept by `step_blockP`.
- Solver: `link_classes` for `keep_vc` (all links keep the interfaces), `short_vc` (up links
  deliver a route heard from the sender, one AS longer, no error), `main_vc` (edge0_0's connected
  route exported directly); `route_vc`/`route_vc_prepare` + `crush` for edge0_0's redistribution
  (Orig.lean); `dominates_vc` for "shortest wins" (Dom.lean); `crush` (cvc5) for the regex facts
  used to derive valley-freedom (Parse.lean). Hand-written Lean only plumbs these results.
- `native_decide` only on structure: `routers_check` (indices, hostnames, no IGP/externals, no
  other dst origination, no add-path, multipath off, session subnets connected, distinct remote
  IPs), `stepCheck`, size, roles, edge0_0's BGP process/policy names and base route, no self
  links, AS tiers from the topology (Parse.lean:96-102), chain certificates.
