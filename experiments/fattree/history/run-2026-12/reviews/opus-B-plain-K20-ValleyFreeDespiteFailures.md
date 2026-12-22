verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-plain-K20-ValleyFreeDespiteFailures, 1432 lines).

- Eventual stability is concluded by `(graph G).eventuallyStable_chains` (Main.lean:75, used by
  Solution.lean:56), on a `SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:65), giving
  `EventuallyStableExcept (bothWays network F)` for any F of at most 9 links.
- Failures are handled by the CB-graph: targets are `best` at every edge router; `cert` uses the
  library's `findChains` to find 10 link-disjoint chains per target, checked by the library's
  `chainsOk ... 9` with `native_decide` (`hcert`, Solution.lean:46); `bothWays_ok` only shows the
  failed directed links come from the given links. No separate failure argument.
- The CB-graph is the argument: predicate `conn` (session next hops resolve; edge0_0 has its
  connected route C0) is a root with no premises at every router (`conn_update`); predicate
  `best` (a destination route is selected and all selected ones have length `dist v`) is a root
  at edge0_0 owning `[conn]` (`root_update`) and a CB-edge u -> v owning `[conn]` for every
  session with dist v = dist u + 1 (`edge_update`); `edge_ne` from the link facts.
- No induction of its own toward stability: the only `induction` (Cands.lean:26) is over a list
  in a fold of the local BGP selection; no recursive defs of its own; the CB-graph theory and the
  chain checker/search are the library's (`CBGraph/Chains.lean`).
- Invariant: `Inv` (selected destination routes are R0 at edge0_0 or learned eBGP routes with
  `PathOk` AS paths; main-RIB destination routes are BGP or C0), proved per update
  (`inv_update`) from network facts checked by `checkB` with `native_decide` (`hcheck`), which
  RULES-b.md leaves free. The requirement follows from `Inv` + `best` (`requirement_of`).
