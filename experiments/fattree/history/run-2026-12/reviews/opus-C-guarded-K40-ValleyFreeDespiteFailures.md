verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K40-ValleyFreeDespiteFailures, 1882 lines).

- CB-graph: `graph hM : SystemCBGraph M.system (Quiet M) Idx {}` (Final.lean:133), concluded by
  `(graph hM).eventuallyStable_chains` with k = 19 in `VF40.main` (Final.lean:175-180), used by
  `valley_free_despite_failures` (Solution.lean:25). Failures handled by the CB-graph: targets
  `sel` of every tier-0 (edge) router with 20 link-disjoint chains each (`chainsTo`/`back`,
  untrusted), checked by `chainsOk` (`chainsB_ok`).
- The CB-graph is the argument: predicates (Nat indices) `0 = conn` (main RIB resolves the
  neighbors), `1 = orig` (edge0_0's connected route for dst in main), `2 = sel` (bgpBest has a
  BGP route for dst that is self-originated or active) (Graph.lean:31). Roots: `conn`
  everywhere, `orig` and `sel` (own `[1]`) at edge0_0. Edges: `sel -> sel` with own `[conn]`
  over every link whose role pair is in `delivers` (e00->aggr0, aggr0->core, core->aggr_p,
  aggr0->edge0_x, aggr_p->edge_p) (Graph.lean:47). `root_conn`/`root_orig`/`root_sel`/`edge_sel`
  are proved from the link VCs and the update's structure.
- No induction of its own toward stability: the only `induction` (Generic.lean:218) is over a
  list, for `localBest_nonempty` (the fold of `localBest` keeps a route per prefix).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (PI v) ∧ AllFwd` (Inv.lean:19); `P role`
  (Defs.lean:43) written by hand on attributes: `isBgpRoute`, `nonRouting`, AS-path rendering
  `""`/`"4200000200"` or literal regexes (`reCore`, `reAggrP`, `reEdge0`, `reEdgeP`, incl. the
  drained aggr0_1's prepending), DOWN present/absent, NO_ADVERTISE/NO_EXPORT absent. Roles by
  hostname. Valley-freedom follows from the interfaces (`vf_role`): each regex's language is
  included in tier patterns of the ASes (`Cre.incl`), a fact about regexes and the topology.
- Symbolic converged predicates: `Q` stated on attributes and the tables.
- Solver: `link_classes keep_vc` (all 64020 link parts incl. edge0_0's main-RIB exports keep
  the receiver's interface; nothing is delivered to edge0_0) (Keep.lean) and
  `link_classes deliver_vc` (delivering links yield a route with the sender as next hop, `Err`
  false) (Deliver.lean). edge0_0's redistribution (not a link) via `process_vc` on the residual
  `Torig` with simp/`crush` (Origin.lean).
- `native_decide` only on structure: `allB` (Facts.lean; index/hostname bridge, BGP without
  multipath, no OSPF/IS-IS/announcements/external peers, routes outside the block except
  edge0_0's connected route, `fwdRouterB`, /31 connected routes of the session addresses,
  roles vs. tiers, `stepCheck`, edge0_0's router id/admin cost/policy names and its policy's
  residual `resolvePolicy ... == Torig`), `chainsB_ok` (chain certificate), `vfB_ok` (regex
  language inclusions, ASes per tier), `regexes_ok` (regex shape), and in `origin_some_vc` a
  protocol-literal membership (`.connected` not in `#[aggregate, bgp, ibgp]`). No BGP route or
  link transfer is computed.
