verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-open-K4-ReachDespiteFailures, 942 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` with k = 1 (Solution.lean:68)
  on `Sol.G : SystemCBGraph network.system (Open network) P {}`, targets `(v, has)` for the
  edge routers (tier 0); each target ends two link-disjoint chains (`cert` from `findChains`,
  checked by `chainsOk` with `native_decide`, Graph.lean:62). The failed links are handled by
  the chains, not by a separate argument.
- The CB-graph is the argument: `conn` (main has a route for every connected prefix) is a root
  at every router; `has` (a best dst route the router exports: active or self-originated, admin
  >= 20 when routing) is a root at edge0_0 with own `[conn]`, and a CB-edge sender -> w (prem
  `has`, own `[conn]`) over every BGP link into w != edge0_0 that passes `edgeOkB` (every dst
  route of `U sender` is exported and imported with a resolving next hop; 32 edges).
  Obligations `conn_update`, `root_e00`, `edge_has` (CB.lean), each about one update.
- WAN (`Open` inputs): the cores' FROM-WAN starts with `if match INTERNAL then return false`
  (`wanShape`, `native_decide` on the policy), `process_rejected` (Wan.lean) shows it accepts
  nothing for dst, and `step_filter` (Input.lean) drops those announcements.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:34) is over a
  list in `localBest`'s fold; `iter 12` (Data.lean:54) computes the route sets `U`.
- Invariant: `KeepsBlock block (U v)` ∧ `AllFwd`, closed by `step_block`/`step_fwd` with
  `blockRouterCheck` (`native_decide`), which RULES-b.md leaves free. FromOrigin from
  `check_origin` on `U`.
