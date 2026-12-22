verdict: compliant

Reviewed 2026-12-22 against RULES-b.md (runs/opus-B-irregular-K12-ValleyFree, 911 lines).

- Eventual stability is concluded by `(graph H).eventuallyStable` (Graph.lean:63, `valleyFree_of`)
  on `graph : SystemCBGraph N.system (Quiet N) Bool {}` (Graph.lean:22), targets `(v, true)`
  for every router; connectivity from the library's `chainsOk` / `findChains` checked under
  `native_decide` (`chainsB`, GenChecks.lean:87, Solution.lean:44) and read back by the
  library's `connected_of_chainsOk` (GenSound.lean, `connected_of_chainsB`).
- The CB-graph is the argument: predicates `QF` (false: every route of `R v` resolves in the
  main RIB; edge0_0's connected dst route is in main) and `QT` (true: a BGP dst route in
  bgpBest that the router sends on), Generic.lean. Roots (`rootsL`): `QF` at every router,
  `QT` at edge0_0 with own `[false]`. Edges (`edgesL`, GenChecks.lean:32, 847 edges): `QT u ->
  QT v` with own `[false]` over every BGP link into a non-origin router along which every BGP
  dst route of `U u` is exported and imported into `R v` (`EdgeSpec`). `root_update` /
  `edge_update` are discharged by `qf_step` (Lemmas.lean:51), `root_qt` (Root.lean:13) and
  `edge_qt` (Live.lean:63).
- Generic.lean / GenSound.lean do not reprove CB-graph theory: Generic.lean holds definitions
  (`Inv`, `QF`, `QT`, `EdgeSpec`, `rootsL`, the `Hyps` structure) and `localBest_has`;
  GenSound.lean only shows the Bool checks give `Hyps` and uses the library's
  `connected_of_chainsOk` for connectivity. The proof is generic in the network and
  instantiated by the checks.
- No induction of its own toward stability: the only `induction` (Generic.lean:54,
  `localBest_has`) is over the list folded by `localBest`; the only recursion is the bounded
  7-round closure `iter` computing the invariant's route sets (Routes.lean:50). No
  time/router/distance induction, no well-founded recursion.
- Property: `QT` gives a selected dst route; every selected dst route is in `U i` by the
  invariant, and `vfAllB` (native_decide) checks every dst route of every `U i` is
  valley-free (`vf_of_vfB`, up-then-down tier path).
- Invariant: computed finite route sets (`KeepsBlock blk (U v)`, closed by `blockRouterCheck`
  under `native_decide`, kept by library `step_block`), plus `AllFwd` and `x.main = mainRib
  rs`, which RULES-b.md leaves free. `native_decide` (Solution.lean:28-44) also checks
  `stepCheck`, indices, next-hop resolvability, origin facts at edge0_0 and the edge list.
