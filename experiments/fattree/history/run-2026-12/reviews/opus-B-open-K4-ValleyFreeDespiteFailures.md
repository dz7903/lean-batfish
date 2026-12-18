verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-open-K4-ValleyFreeDespiteFailures, 1294 lines).

- Eventual stability is concluded by `G.eventuallyStable_chains` (Proof.lean:474-479, used by
  Solution.lean:22), on `G : SystemCBGraph N.system (Open N) Idx {}` (Proof.lean:399), with
  k = 1 and the failed links `bothWays N F`, |F| <= 1 (`failed`, Proof.lean:453). Failures are
  handled by the CB-graph: every target `(edge router, .dst)` ends 2 pairwise link-disjoint
  chains, certificates from `findChains` checked by the library's `chainsOk` via `native_decide`
  (Checks.lean:207-209, Proof.lean:27, 469).
- The CB-graph is the argument. Predicates `Idx = conn | dst` (Proof.lean:119): `conn` (main
  RIB is a `mainRib` holding the admin-0/metric-0 connected routes) is a root at every router
  (`root_conn`); `dst` (bgpBest has an exported, non-connected dst route) is a root at edge0_0
  with own `[conn]` (`root_dst`, Proof.lean:180: origination via the network statement,
  own routes win by `selectBgp_dominant`); CB-edges `u.dst -> v.dst`, own `[conn]`, over each
  BGP link u -> v passing `edgeOkB && activeB` (Checks.lean:184-192, 32 edges), discharged by
  `edge_dst` (Proof.lean:284) with the real update (export, import, next-hop resolution,
  selection, main-RIB activity). The requirement's first half comes from the `dst` targets.
- No induction of its own toward stability: the only `induction` (Lemmas.lean:71,
  `localBest_network`) is over a list in the fold of `localBest`. No recursive theorems;
  `iterU` (Checks.lean:62) is a fixed 12-step computation of the route sets, not a proof.
  The CB-graph theory is not reproved.
- Invariant: computed finite route sets `U` (`KeepsBlock`, Proof.lean:76), closure checked by
  `blockRouterCheck` (`native_decide`); valley-freeness of all routes in `U` by `valleyB`
  (`native_decide`, Proof.lean:22, 433-449). Block.lean copies the library's
  `bgpCandidates_block`/`bgpStep_block`/`step_block` with the WAN menu replaced by an
  import-rejection hypothesis, proved symbolically in Reject.lean (FROM-WAN's first clause
  rejects prefix-list INTERNAL). This is invariant machinery, which RULES-b.md leaves free.
