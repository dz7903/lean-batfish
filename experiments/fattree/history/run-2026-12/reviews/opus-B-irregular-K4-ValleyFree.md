verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-irregular-K4-ValleyFree, 961 lines).

- Eventual stability is concluded by `Sol.graph.eventuallyStable` (Solution.lean:21) on
  `graph : SystemCBGraph network.system (Quiet network) Idx {}` (Proof.lean:472), targets
  `(v, sel)` for every router, connectivity by `connected roots edges v .sel` under
  `native_decide` (Proof.lean:31-33, read back by `Connected.of_connected`, Proof.lean:516).
- The CB-graph is the argument: predicates `conn` (every neighbour address of `connIps v`
  resolves in the main RIB), `conn0` (edge0_0's connected dst route `c0` is in main) and `sel`
  (a dst route of the computed top class `G v` in bgpBest, exportable/active), Proof.lean:121.
  Roots: `conn` at every router, `conn0` at edge0_0, `sel` at edge0_0 with own `[conn0]`
  (Compute.lean:187). Edges: `sel` u -> `sel` v with own `[conn]` for every BGP link into a
  non-origin router passing `edgeB` (Compute.lean:194, 24 edges): every `G u` route exported
  over the link is imported for dst with a resolvable next hop and lands in `G v`'s source
  class. `root_update` / `edge_update` (Proof.lean:486-514) are discharged by `root_conn`,
  `root_conn0`, `root_sel0` and `edge_sel` (Proof.lean:146-358), using dominance of `G` over
  the rest of `U1` (`select_G`, from `domB`).
- No induction of its own toward stability: the only `induction` (Generic.lean:72,
  `localBest_step_network`) is over the list folded by `localBest`; the only recursion is the
  bounded 8-round closure `iterU`/`iterU2` computing the invariant's route sets
  (Compute.lean:58, 110). No time/router/distance induction, no well-founded recursion.
- Property: the requirement is read off `sel` plus the invariant: every selected dst route is
  in `U1 i`, and `valleyAllB` (native_decide, Proof.lean:27) checks every dst route of every
  `U1 i` has an up-then-down tier path (Solution.lean:23-37).
- Invariant: computed finite route sets (`KeepsBlock blk U1 ∧ KeepsBlock blk2 U2`, closed by
  `blockRouterCheck` under `native_decide`, Proof.lean:15-19, kept by `step_block`), which
  RULES-b.md leaves free. `native_decide` (Proof.lean:15-35) also checks `stepCheck`,
  `routerFactsB` (incl. `domB`), `originFactsB` (incl. `originB`, `origSrcB`), edge
  distinctness and connectivity.
