verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-guarded-K20-ValleyFree, 847 lines).

- Eventual stability is concluded by `(cbGraph h).eventuallyStable` (Proofs.lean:345), on a
  `SystemCBGraph network.system (Quiet network) Bool {}` with targets `(v, true)` for every
  router; connectivity from `connected_of_mem_closure` on a computed closure (8 rounds).
- The CB-graph is the argument: `false` (conn: connected routes for next hops, and the origin's
  10.0.0.0/24, in the main RIB) is a root at every router; `true` (sel: selects and exports a
  BGP route for dst) is a root at edge0_0 owning `false`, with CB-edges `true -> true` on the
  4000 sessions passing `edgeCheck`, owning `false`. `conn_step`, `origin_step`, `edge_step` are
  the CB-graph's obligations.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:21) is a list
  induction in a fold.
- Invariant: computed finite route sets (`KeepsBlock` with `U`, 42202 routes, closed by
  `blockRouterCheck`/`native_decide`), which RULES-b.md leaves free. The valley-free half of
  the requirement follows from the invariant (`vfB` on every route of `U v`, sound by `vf_of`).
