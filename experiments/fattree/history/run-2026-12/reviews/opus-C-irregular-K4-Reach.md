verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K4-Reach, 968 lines).

- CB-graph: `Trial.G : SystemCBGraph network.system (Quiet network) Idx {}` (Solution.lean:21),
  concluded by `Trial.G.eventuallyStable` (Solution.lean:44) with targets `(v, sel)` for every
  router; connectivity by `native_decide` (CB.lean:45 `connected_ok`). Reach is read off `sel`
  directly (Solution.lean:51).
- The CB-graph is the argument: predicates `conn` (main RIB resolves every BGP neighbour's
  address; at edge0_0 also a routing dst route) and `sel` (a dst route of the role's BGP
  interface in bgpBest), CB.lean:21. Roots: `conn` at every router (`root_conn`, CB.lean:86) and
  `sel` at edge0_0 with own `conn` (`root_sel`, CB.lean:133, origination). Edges: `sel -> sel`
  with own `conn` over the 19 sessions of `cbLinks` (Defs.lean:87), a spanning tree from
  edge0_0 covering all 20 routers, avoiding the absent core1-aggr1_0 link; each edge is checked
  to be a session (Facts.lean:68). `edge_sel` (CB.lean:175) does the per-edge work from the
  solver's delivery VC.
- No induction of its own toward stability: the only `induction`s (Lemmas.lean:75, 83,
  `foldl_cover`) are over a list in the fold of `localBest`. No recursive theorems.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v) ∧ AllFwd` (Main.lean:220); `P` is
  `IfOf (roleOf v)` (Defs.lean:73), hand-written predicates on attributes per role (generated
  flag, NO_ADVERTISE/NO_EXPORT, the DOWN community 65000:1, AS-path regexes `reA0`/`reCore`/`reAP`
  on the rendering, empty path and nonRouting for edge0_0's own route; any BGP route for the
  other edges). `roleOf` is a literal index table; no route lists. Converged predicates `Q` are
  stated on tables and the same attribute predicates.
- Solver: every link condition by `link_classes` in the default solver mode (Links.lean:8, 11):
  `keepTable` (all 64 sessions plus edge0_0's two main-RIB exports) and `deliverTable` (the 19
  CB-edge sessions, a route with next hop the sender is delivered). Origination at edge0_0 by
  `route_vc` (Redist.lean:17). One trivial branch (edge0_0's connected route over the BGP
  `transfer`, which drops a route with no BGP attributes) uses the library's `triple_bgp_none`
  (Main.lean:160), the same as in opus-C-plain-K4-Reach; its main-RIB transfer is solver-proved
  (`keep_main`). Own lemma `exports_mem_adv` (Lemmas.lean:93) is model plumbing (a best path is
  in the export list when the session advertises inactive routes); the policy result it uses
  comes from the solver's `deliver_ok`.
- `native_decide` only on structure (Facts.lean:49-71, CB.lean:43-46): indices, hostnames,
  absence of OSPF/IS-IS/external peers, configured routes/announcements/aggregates outside the
  destination except edge0_0's connected dst route, connected /31s of the neighbours, session
  flags (no add-path, advertise-inactive), `stepCheck`, size, edge0_0's BGP process, origination
  list and redistribution policy name, `cbLinks` sessions, edge distinctness and CB connectivity.
  None checks what a link carries. No finite route list in the invariant (audit ok).
