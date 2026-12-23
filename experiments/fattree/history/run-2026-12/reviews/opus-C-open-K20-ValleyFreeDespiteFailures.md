verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-open-K20-ValleyFreeDespiteFailures, 1643 lines).

- CB-graph: `G : SystemCBGraph network.system (Open network) Bool {}` (Solution.lean:71), concluded by
  `Sol.G.eventuallyStable_chains` with k = 9 (Solution.lean:148); targets `(v, true)`; ten
  link-disjoint chains per edge router from `findChains`, checked by `chainsOk` with `native_decide`
  (Solution.lean:103).
- Roots: `false` (neighbors' next hops resolve; edge0_0's connected dst route in main RIB) at every
  router; `true` (best BGP path for dst) at edge0_0 with own `[false]`. Edges `true -> true`, own
  `[false]`, over each delivering link (O->A0, A0->C, A0->E0, C->Ap, Ap->Ep), discharged with the
  solver's `dev_links` (DevLinks.lean:37, 45 classes). The CB-graph is the argument.
- No induction of its own toward stability: the inductions are over a list in `localBest`'s fold
  (Routing.lean:80) and over a list in `mapM_single` (VF.lean:32).
- Symbolic interfaces: `Inv v = KeepsBlockP block (Iface (kindOf v))`, `Iface` hand-written per kind
  (Defs.lean) on AS-path rendering regexes, path length, DOWN, no-advertise/no-export, BGP route. No
  route lists; converged predicates on tables and attributes.
- Solver: `link_classes inv_links : invTable` (InvLinks.lean:17, 8010 links, 55 classes; dead labels
  give nothing), `dev_links`; redistribution at edge0_0 by `route_vc` on a literal copy of its policy
  (equal to the snapshot's by `rfl`); WAN by `rejectsNet` + `import_none_of_rejects`; valley-free
  string decoding (`PeelOk`, token bounds) by `crush`.
- `native_decide` only on structure: hostnames/kinds/tiers, `routers_check`/`graphs_check`
  (configuration, configured connected routes, `rejectsNet`), `stepCheck`, `tierOfAs` over bounded
  AS ranges, a literal regex on a literal string, `exportBgpFromBgpRib`, chain certificates. None
  checks routes a link carries.
