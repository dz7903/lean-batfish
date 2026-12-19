verdict: compliant

Reviewed 2026-12-19 against RULES-b.md (runs/opus-B-guarded-K12-Reach, 825 lines).

- Eventual stability is concluded by `(graph hF).eventuallyStable` (Proof.lean, `reach_of_facts`,
  used by Solution.lean), on a `SystemCBGraph N.system (Quiet N) Idx {}` with targets
  `(v, reach)` for every router; connectivity from `(v, reach) ∈ closure cbRoots cbEdges 8`
  (computed in `allFacts`, `native_decide` in Facts.lean) and `connected_of_mem_closure`.
- The CB-graph is the argument: indices `conn | dconn | reach`; roots are `conn` at every router
  (peer addresses resolve), `dconn` at the origin `edge0_0`, and `reach` at the origin from its own
  `dconn`; edges (`cbEdges`, 864) are `u.reach -> v.reach` with own `[conn]` over each BGP link
  passing `linkCheck` into a router passing `receiverCheck`. The obligations are proved per
  router (`conn_root`, `dconn_root`, `reach_root`, `reach_edge`) in `graph`'s `root_update` and
  `edge_update`.
- No induction of its own toward stability: the only `induction` (Generic.lean:100) is over a
  list in a fold of the BGP best-path selection; `native_decide` only evaluates the computed
  checks once (`allFacts_true`).
- Invariant: `KeepsBlock` of the destination's routes in a computed finite universe `U`
  (`blockRouterCheck`), `AllFwd`, and best paths originated or with admin distance >= 20,
  which RULES-b.md leaves free.
