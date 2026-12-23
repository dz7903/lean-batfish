verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-open-K20-ValleyFree, 1660 lines).

- CB-graph: `G : SystemCBGraph network.system (FatTree.Open network) Bool {}` (Final.lean:53),
  concluded by `G.eventuallyStable` (Final.lean:125) with targets `(v, true)` for all routers;
  connectivity by `native_decide` on the closure in 7 rounds (Final.lean:80).
- Roots: `false` (`NhQ`: session next hops resolve; edge0_0's connected dst route in main RIB) at
  every router (`nh_root`); `true` (`SelQ`) at edge0_0 with own `[false]` (`origin_root`). Edges
  `true -> true`, own `[false]`, over every `delivT` session (e00->aggr0, aggr0->core,
  aggr0->edge0_x, core->aggr p, aggr p->edge p), discharged by `deliver_edge` with the solver's
  `delivOk` (Graph.lean:291). The CB-graph is the argument.
- No induction of its own toward stability: the only `induction` (Decode.lean:177) is over a
  regex `Star` derivation (characters of a rendering).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` (Main.lean:245), `PR` hand-written per
  role (Defs.lean) on AS-path rendering regexes, DOWN, no-advertise/no-export, `generated`,
  `nonRouting`, `receivedFrom`. No route lists. Converged predicates on tables and attributes.
- Solver: `link_classes keepOk : keepT` (Links.lean:53, 8000 sessions + edge0_0 main-RIB
  exports, 32 classes) and `link_classes delivOk : delivT` (Links.lean:81, 25 classes). WAN by
  `rejectsNet` + `import_none_of_rejects`.
- Redistribution (not a BGP link): `native_decide` checks that each router's redistribution
  policy residual for dst equals a literal tree (`treeO` at edge0_0, rejection elsewhere;
  Checks.lean:67), and `redist_origin` (Main.lean:144) reads the originated route's attributes
  from that tree by `simp`. The check compares policy residuals (configuration) and evaluates no
  route; within the rules, though it is not the solver.
- `native_decide` otherwise only on structure: `routerOk` (config bridge, roles/tiers,
  configured routes, no OSPF/IS-IS, session flags, multipath off, `exportBgpFromBgpRib`),
  `stepCheck`, regex/Cre inclusion and `checkAll` facts for valley-freeness (Checks.lean:111-132),
  closure. None checks routes a link carries.
