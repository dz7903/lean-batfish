verdict: compliant

Reviewed 2026-12-23 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K20-ValleyFree, 1796 lines).

- CB-graph: `Proof.graph : SystemCBGraph network.system (FatTree.Quiet network) Ix {}`
  (Graph.lean:65); concluded by `Proof.graph.eventuallyStable` in `valley_free`
  (Solution.lean:25) with targets `(v, sel)` for every router; the `Requirement` follows from
  `Sel` plus the invariant (any best route fits the interface, `vf_of_iface`, Final.lean:212).
  Connectivity: `connected_sel` (Graph.lean:160) builds `Connected roots edges v .sel` from
  `feedB` (`native_decide`: every non-origin router has a BGP link from a sender whose class
  pair is a CB-edge pair) and the strict class level `lvl` (`lvl_lt`).
- The CB-graph is the argument: predicates `Q` (Graph.lean:29) `res` (main RIB resolves every
  BGP neighbour address), `conn` (origin's main RIB holds its connected dst route) and `sel` (a
  bgpBest dst route of the interface, active in main or the origin's own; Edge.lean:19-29).
  Roots (Graph.lean:36): `res` at every router, `conn` at edge0_0, `sel` at edge0_0 with own
  `[conn]`. Edges (Graph.lean:40): `sel -> sel` with own `[res]` over every BGP link whose class
  pair satisfies `cbPair` (o->a0, a0->c, c->a, a0->e0, a->e). Obligations: `root_res`
  (Edge.lean:68), `root_conn`/`root_sel` (Root.lean:215/227, candidates all own by
  `origin_cands_fit` with the solver's `toOrigin_vc`), `edge_sel` (Edge.lean:177, delivery from
  the solver's `deliver_vc`, activity via `step_main_blockP`).
- No induction of its own toward stability: `conn_sel` (Graph.lean:131) is an induction on the
  class level (0..4) that only builds the CB-graph's `Connected` certificate (the library's
  `connected` closure being too slow at 500 routers); it proves nothing about states or time.
  Others: `foldl_localBest` (Root.lean:46, list fold of `localBest`), Vf.lean:60/102/132/196
  (regex star language, `spaced`, intercalate, token list, decoding a rendering), `pw_const`
  (Final.lean, list pairwise). No time/router/distance induction; CB-graph theory not reproved.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` with `P i = Iface (clsOf i)`
  (Keep.lean:20), kept by `step_blockP` (`inv_step`, Keep.lean:196). `Iface`/`InB`/`IfaceB`
  (Iface.lean:54-79) are hand-written attribute predicates per hostname class: AS-path rendering
  = `""` / `"4200000200"` or matched by literal regexes `reC`/`reA`/`reE` (pre-parsed `Regex`
  ASTs written as constants, source strings in the docstrings, no reference to the network),
  DOWN community `65000:1` absent/present, `Sendable` (no NO_ADVERTISE/NO_EXPORT),
  `generated = false`, `nonRouting = false` off the origin; the origin may also hold non-BGP
  non-generated routes. No lists of routes.
- Symbolic converged predicates: `Res`, `Conn`, `Sel` are on the routers' tables (main,
  bgpBest) and route attributes; no route lists.
- Solver: every link condition by `link_classes` (crush, z3 per NOTES) on `LinkTable`s
  (Tables.lean) over all 7838 BGP links: `keep_vc` (Links.lean:9, interface preserved),
  `main_vc` (Links2.lean:9, origin's main-RIB export lands in the receiver's interface),
  `toOrigin_vc` (Links2.lean:13, nothing comes back to the origin), `deliver_vc` (Links3.lean:9,
  CB-edge links deliver a route of the receiver's interface with the sender's address as next
  hop, `Err := False`). Origination (`origin_redistribute`, `origin_redistribute_some`,
  OriginVc.lean) is the origin's redistribution policy, not a link; closed by the library's
  `route_vc_prepare` (vcgen + simp) on a symbolic route without a residual `crush` call.
- native_decide: `routers_ok` (Facts.lean:52: index, hostname/uniqueness bridge to the snapshot,
  class/origin agreement, base/statics/generated/OSPF/IS-IS/announcements/aggregates outside the
  block except the origin's non-BGP route, no OSPF/IS-IS, no external peers, no multipath/add-path,
  export-from-BGP-RIB, /31 connected route per session), `size_eq`, `origin_ok` (origin's
  connected dst route literal and redistribution policy name), `origin_pol` (Root.lean:127,
  policy exists), `step_check` (library `stepCheck`), `feed_ok` (CB-graph connectivity),
  `tiers_ok`/`host_tiers_ok` (tiers of literal AS numbers and hostnames on the topology),
  `reC_ok`/`reA_ok`/`reE_ok` (regex repetition-free, anchors, inclusion of the interface regexes
  in canonical AS-block languages: regex parsing on hand-written literals). None checks a route
  a link carries.
