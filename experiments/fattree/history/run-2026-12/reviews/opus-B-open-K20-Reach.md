verdict: compliant

Reviewed 2026-12-23 against RULES-b.md (runs/opus-B-open-K20-Reach, 893 lines).

- Eventual stability is concluded by `(cbGraph h).eventuallyStable` (Graph.lean:364), on a
  `SystemCBGraph N.system (FatTree.Open N) Nat {}` (Graph.lean:331) with targets `(v, 2)` for
  every router; connectivity from `closure` membership inside `allChecks` (one `native_decide`,
  Solution.lean:26).
- The CB-graph is the argument: roots `(v, 0)` (next hops resolve) for every router,
  `(edge0_0, 1)` (connected dst route in main RIB) and `(edge0_0, 2)` own `[1]`; edges
  `(u, 2) -> (v, 2)` own `[0]` over each BGP link passing `edgeB` (every candidate route of `U u`
  is exported and imported with next hop = session remote IP, Checks.lean:100). The obligations
  are `root_vc` / `edge_vc`.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:81) is over a list
  in a fold. The fixpoint `U` is computed data, checked closed by `blockRouterCheck`.
- Invariant: computed finite route sets (`KeepsBlock` with `U`, ~42k routes), which RULES-b.md
  leaves free. WAN imports of dst rejected by `Reject.lean` (FROM-WAN's first statement).
