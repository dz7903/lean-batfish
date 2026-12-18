verdict: compliant

Reviewed 2026-12-09 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K4-Reach, 1099 lines).

- CB-graph: `Proof.G : SystemCBGraph network.system (Quiet network) Idx {}` (Graph.lean:324),
  concluded by `G.eventuallyStable` with targets `(v, .sel)` for all 20 routers
  (Solution.lean:22); connectivity by `native_decide` (`targets_connected`, Graph.lean:361).
  Predicates `Conn` (main RIB resolves every neighbor's address; edge0_0's holds its connected
  route for dst) and `Sel` (bgpBest has a BGP route for dst, self-originated or active in main).
  Roots `conn` everywhere and `sel` at edge0_0 (own `conn`, Graph.lean:46); CB-edges
  `sel u -> sel v` (own `conn`) over every existing link with `delivers (roleOf u) (roleOf v)`
  (e00->a0, a0->core, a0->edge0_1, coreL->apL, coreR->apR, ap->edge; Defs.lean:83,
  Graph.lean:50). Obligations: `conn_update`, `sel_root`, `sel_edge` (Graph.lean:139/188/247).
  No own induction toward stability (Lemmas.lean:101 is a list induction over the `localBest`
  fold, `localBest_nonempty`).
- Symbolic interfaces: `Inv v = KeepsBlockP blk (I (roleOf v))` (Invariant.lean:249);
  `I`/`J`/`JE00`/`Attrs` (Defs.lean:45-80) are hand-written on attributes: exact AS-path
  renderings per role (one or two literal strings; NOTES says regexes timed out in the solver),
  the `65000:1` community, no-advertise/no-export, `receivedFrom = self`, generated/nonRouting.
  `roleOf` is a literal index table. No route lists.
- Guarded specifics: the interfaces follow the policy: `a0` routes lack `DOWN`; `coreR`'s path
  carries drained aggr0_1's three prepends (`4200000101` x4); `apL`/`apR` routes carry `DOWN`
  (added by cores' TO-AGGR), so aggregation routers' TO-CORE (deny `DOWN`) sends nothing up;
  edge routers' interface is any BGP route, kept out of the aggregation routers by the edges'
  TO-AGGR and the aggregation routers' FROM-EDGE prefix lists; cores' routes are kept out of
  the aggregation routers by FROM-CORE's AS-path list POD. The solver checks all of these
  through the `keep` labels.
- Symbolic converged predicates: `Conn` and `Sel` on tables and attributes (Graph.lean:28,36).
- Solver: one `link_classes` (Links.lean:9) proves all 98 link conditions: `keep` on every
  BGP link (64), `keepMain` for edge0_0's main-RIB exports (2) and `deliver` (receiver's
  interface, next hop the sender, no error) on the 32 CB-edge links, used in `send_ok`
  (Invariant.lean:171,185) and `sel_edge` (Graph.lean:259). Origination by `route_vc`
  (`redist_vc`, `redist_keep`, Origin.lean:14/37). One trivial branch (a route without BGP
  attributes over the BGP export, which exports nothing) uses the library lemma
  `triple_bgp_none` (Invariant.lean:169), and redistribution of a BGP route uses
  `redistribute_bgp` (Invariant.lean:196, it gives nothing); neither is a condition on a route a
  BGP link carries, so this is within the rules.
  Selection needs no dominance: `selectBgp_nonempty` plus the invariant.
- `native_decide` only on structure (Facts.lean:41-75, Graph.lean:363): size, indices, empty
  OSPF/IS-IS/statics/generated/aggregates/announcements/external peers, keepsAdmin,
  exportBgpFromBgpRib, multipath off, add-path and session admin distances, connected /31s of
  the neighbors and that only edge0_0 has a (connected) base route for dst, `stepCheck`,
  edge0_0's config by hostname, its origination list and redistribution policy name,
  CB-graph connectivity. `decide` only on literals (24 < 33, 31 < 33, 12 < 20). No route a BGP
  link carries is evaluated.
