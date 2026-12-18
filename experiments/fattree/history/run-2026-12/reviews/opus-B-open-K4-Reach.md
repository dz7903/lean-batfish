verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-open-K4-Reach, 944 lines).

- Eventual stability is concluded by `SystemCBGraph.eventuallyStable` (Solution.lean:62) on
  `Proof.G : SystemCBGraph network.system (Open network) Idx {}` with targets `(v, sel)` for all
  20 routers; connectivity by `connected_ok` (`native_decide`, Graph.lean:169).
- The CB-graph is the argument: predicate `conn` (main has a usable route for every connected
  prefix, so next hops resolve) is a root at every router; `sel` (bgpBest selects a dst route
  that is active or edge0_0's own exported route) is a root at edge0_0 with own `[conn]`, and a
  CB-edge u -> v (prem `sel`, own `[conn]`) over every BGP link into v != edge0_0 that passes
  `linkB` (every dst route of `U u` is exported, imported and gets a next hop covered by v's
  connected routes). Obligations `root_conn`, `root_sel`, `edge_sel` (VCs.lean), each about
  one update; the graph's fields are filled in Solution.lean:19-37.
- WAN (`Open` inputs): the cores' FROM-WAN policy is shown to reject every dst announcement
  (`importRoute_rejects` with `rejectsB`), so the update equals the update on the filtered
  input (`step_filter`). A configuration argument, not about stability.
- No induction of its own toward stability: the two `induction`s (Lemmas.lean:94, 194) are
  over lists (`collect_filter`, `foldl_cover` in `localBest`); `iterA 6` (Defs.lean:46)
  computes the route sets `U`, not a convergence argument.
- Invariant: `KeepsBlock blk (U v)` ∧ `AllFwd` ∧ `Kind` of bgpBest, closed by `step_block`/
  `step_fwd` with `routersB` (`native_decide`), which RULES-b.md leaves free. FromOrigin from
  `uB` on `U`.
