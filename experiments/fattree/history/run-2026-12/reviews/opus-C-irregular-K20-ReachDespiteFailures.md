verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K20-ReachDespiteFailures, 1285 lines).

- CB-graph: `graph : SystemCBGraph network.system (FatTree.Quiet network) Pred {}` (Graph.lean:363),
  concluded by `graph.eventuallyStable_chains` with k = 9 (Solution.lean:26); chains per edge router
  from `findChains`, checked by `chainsOk` with `native_decide` (Chains.lean:23).
- Roots: `conn` at every router (own `[]`, `conn_update`); `sel` at edge0_0, own `[conn]`
  (`sel_origin`). Edges: one per delivering link (edge0_0->aggr0, aggr0->core, aggr0->edge0_x,
  core->aggr, aggr->edge), prem `sel`, own `[conn]` (`sel_edge`, from the solver's `deliver_vc`).
  The CB-graph is the argument.
- No induction of its own toward stability: the inductions (Lemmas.lean:30,34) are over a list in a
  generic fold lemma (`foldl_has`).
- Symbolic interfaces: `Inv v = KeepsBlockP block (Pof v)` (Graph.lean:27), `P` hand-written per role
  (Defs.lean) with regexes `reA0`, `reC`, `reA` on the AS-path rendering, DOWN, no-export,
  no-advertise, `bgp`/`generated`/`nonRouting`. No route lists; converged predicates on tables and
  attributes.
- Solver: `link_classes keep_vc : keepTable` (7848 links, 125 classes) and
  `link_classes deliver_vc : deliverTable` (3919 links, 103 classes) (Vcs.lean:19,24); redistribution
  at edge0_0 by `route_vc` (`orig_vc`, `orig_some`, remaining goals by `crush`).
- `native_decide` only on structure: `allOk` (router/session configuration, hostname bridge, origin
  policy names and its configured connected route, edge tiers, `stepCheck`), `exportOk`, chain
  certificates. None checks routes a link carries.
