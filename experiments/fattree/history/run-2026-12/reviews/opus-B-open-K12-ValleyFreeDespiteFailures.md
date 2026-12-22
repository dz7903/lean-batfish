verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-open-K12-ValleyFreeDespiteFailures, 1203 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` (Solution.lean:26) with k = 5
  and F₀ = F, on a `SystemCBGraph network.system (Open network) Idx {}` (Graph.lean:414); targets
  are `(i, sel)` for every edge router (Defs.lean:128). check.log:161-162 confirms the dependency
  on `SystemCBGraph.eventuallyStable_chains`.
- The CB-graph is the argument: indices `conn | sel` (Defs.lean:78); roots (`rootsL`,
  Defs.lean:121) are `conn` at every router with no own predicates (next hops resolve, base
  routes in main) and `sel` at `edge0_0` from its own `conn`; edges (`edgesL`, Defs.lean:114;
  864 links with `hasRoute` and `edgeOkB`/`linkOk`) are `u.sel -> v.sel` with own `[conn]`.
  The obligations are proved generically (`root_conn` Graph.lean:181, `root_sel` Graph.lean:244,
  `edge_sel` Graph.lean:314) and plugged into `G` (Graph.lean:425-435); the requirement follows
  from `Q sel` at the edge routers plus the invariant and `valleyB` on every route of `U`
  (Solution.lean:29-46).
- Link failures are handled by the CB-graph: `findChains 6` certificates (Defs.lean:133-137)
  give six link-disjoint chains per target, checked by `chainsOk ... 5` (Checks.lean:70-71); the
  solution only shows that `bothWays F` lies within F up to direction (Solution.lean:47-55).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:27) is over a list
  in the `localBest` fold. `computeU` (Defs.lean:57-61) is a fuelled fixpoint computing the route
  sets `U`, used only as data that `blockRouterCheck` closes; it is not a stability argument.
  `native_decide` evaluates only Boolean checks (Checks.lean:59-71).
- Invariant: `KeepsBlock blk U ∧ AllFwd` (Graph.lean:68), kept via `step_blockR` (Block.lean:136,
  a per-step copy of the library's `step_block`, not CB-graph theory) with the cores' FROM-WAN
  import rejecting the destination (`importRoute_rejects`, Wan.lean:107), which RULES-b.md
  leaves free.
