verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K20-ReachDespiteFailures, 1419 lines).

- Eventual stability by `G.eventuallyStable_chains` with k = 9 (Solution.lean:115) on
  `G : SystemCBGraph network.system (Quiet network) Idx {}` (Solution.lean:72); chains to the
  200 edge routers found by `findChains` and checked by `chainsOk` under `native_decide`
  (`certOk`). Failures are handled by the chains.
- The CB-graph is the argument: predicates `base` (neighbor addresses resolve in main; edge0_0
  holds its connected dst route) and `sel` (edge0_0 selects its originated route; elsewhere an
  active best dst path and all main/best dst routes are shortest, `SelD`). Roots: `base` at
  every router, `sel` at edge0_0 with own `[base]`. Edges: `sel u -> sel v` with own `[base]`
  over every link with dist v = dist u + 1. Obligations `base_root`, `sel_root_o`, `sel_edge`
  (Roots.lean, Edge.lean).
- No induction of its own toward stability: the only `induction` (Roots.lean:41, `fold_cover`)
  is over a folded list.
- Symbolic interfaces: `KeepsBlockP block (Iface (dist v))`, `IfaceD d` written by hand on
  attributes (weight, local pref, protocol, origin mechanism, no-advertise/no-export absent,
  `containsAs path 4200000200`, length >= d, and at length d the rendering in a literal regex
  of shortest paths); converged predicate `SelD d` on attributes and tables.
- Solver: every link by `link_classes` (Links.lean: 12020 keep/shortest conditions;
  LinksDel.lean: 4000 delivery conditions in checked mode with `regular` + `crush`);
  edge0_0's redistribution by `route_vc` (Step.lean); selection by `dominates_vc` (Edge.lean).
- `native_decide` only on structure: `allRoutersOkB` (indices, empty IGP/statics/peers, config
  flags, the routers' own connected base routes, hostnames, session facts), `stepCheck`,
  sizes, edge0_0's BGP process and redistribution policy name, chain certificates.
