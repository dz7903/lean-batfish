verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K20-ValleyFreeDespiteFailures, 1703 lines).

- Eventual stability by `Trial.graph.eventuallyStable_chains` (Solution.lean:27) with k = 9 on
  `graph : SystemCBGraph network.system (Quiet network) Nat {}` (CB.lean:439); targets are
  predicate 1 at every edge router (`targets`, by `roleTier (role v) == 0`), ten link-disjoint
  chains per target found by `findChains` and checked by `chainsOk` under `native_decide`
  (`chains_ok`, CB.lean:460); failures handled by the chains, not by the proof (Solution.lean
  only shows each failed link is a `sameLink` of a listed pair).
- The CB-graph is the argument: predicates 0 (neighbors' /31 addresses resolve in the main RIB),
  1 (a selected dst route in `bgpBest` that is in the main RIB, or at edge0_0 its own originated
  route with `receivedFrom = self`), 2 (edge0_0 holds its connected dst route). Roots: 0 at every
  router, 2 at edge0_0, 1 at edge0_0 with own `[2]`. Edges: `1 u -> 1 v` with own `[0]` over the
  non-main links of `deliverTable` whose role labels pass `chainLabel` (e0->a0, a0->c, a0->e0x,
  c->aP, aP->eP). Obligations `root0`, `root2`, `root1`, `edge_core`/`edge_update`,
  `inv_update` (CB.lean), selection facts from library lemmas plus Glue.lean.
- No induction of its own toward stability: inductions are over lists in Glue.lean:46 (the
  `localBest` fold keeps a route per prefix) and in Bridge.lean (`wordsCre`/`shapesCre` languages,
  `intercalate_inj` over characters, `render_parse` over AS-path segments, `mapM` over segments).
- Symbolic interfaces: `Inv v = KeepsBlockP (· == dst) (Iface (role v)) ∧ AllFwd`, `Iface`
  (Defs.lean:103) written by hand per role: AS-path rendering found by a repetition-free regex
  over the AS words of each tier (word lists from the configurations' AS numbers, no routes),
  DOWN community 4259840001 present/absent, NO_ADVERTISE/NO_EXPORT absent, `generated`,
  `nonRouting`; edge0_0 holds its connected route or `Orig` (empty rendering, `receivedFrom =
  self`). Converged predicates `Q` (CB.lean:87) on attributes and tables.
- Solver: every BGP link (and edge0_0's main-RIB export) by `link_classes keep_vc : keepTable`
  (Keep.lean, keep within the receiver's interface); CB-edge links by
  `link_classes deliver_vc : deliverTable` (Deliver.lean, route delivered with the sender's
  address as next hop, no error); origination at edge0_0 by `route_vc` (`orig_keep`) and
  `route_vc_prepare` (`orig_deliver`, with `simp_all` closing the residue) in Orig.lean.
- `native_decide` only on structure: `allChecks_ok` (Inv.lean:73: stepCheck, indices,
  forwarding/multipath/aggregates/OSPF/IS-IS/announcements/external peers/add-path absent,
  generated/static/base routes outside the block except edge0_0's connected route, redistribution
  policy name, neighbors on connected /31s, edge0_0 at index 300 with the snapshot's unique
  hostname, roles), `origPolicy_isSome` (CB.lean:221, policy name present in the config),
  `chains_ok` (CB.lean:460, chain certificates), `bridgeChecks_ok` (Bridge.lean:110: regex
  repetition-freedom/anchors, `Cre.incl` of each role's regex in its AS-set shapes, tiers of AS
  numbers and hostnames, up-then-down of the shapes).
