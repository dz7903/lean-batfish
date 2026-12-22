verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-open-K12-ValleyFreeDespiteFailures, 2154 lines).

- Eventual stability: `G.eventuallyStable_chains` with up to 5 failures (Graph.lean:325), on
  `G : SystemCBGraph network.system (FatTree.Open network) Pred {}` (Graph.lean:290). Targets
  are `(v, has)` for every edge router (tier 0, Graph.lean:310). Each target needs 6
  link-disjoint chains. `cert` is the untrusted `findChains` (Graph.lean:315), checked by
  `chainsOk roots edges 5` (`cert_ok`, `native_decide`, Graph.lean:318). The failed links enter
  only through the theorem's `bothWays`/`sameLink` side condition (Graph.lean:334-347).
  Valley-freedom of every selected route follows from the invariant (`valley`, Graph.lean:328).
- The CB-graph is the argument. Roots (Graph.lean:46): `conn` (the main RIB resolves the
  neighbors' addresses) at every router (`conn_update`); `orig` (the connected dst route is in
  the main RIB) at edge0_0; `has` at edge0_0 with own `[orig]` (`has_root`, from the solver's
  `e00_redist_some`, Origin.lean:88). Edges (Graph.lean:51): sender `has` -> receiver `has` with
  own `[conn]`, over every BGP link whose role label is `isCB` (e00->a0, a0->core, a0->e0,
  core g->aggr g, aggr->edge; Defs.lean:591/637). `has_edge` (Graph.lean:231) discharges them
  with `link_vc`, the solver's delivery post on that link (Graph.lean:243).
- No induction of its own toward stability. The file has no `induction` tactic. The structural
  recursions are `foldl_keepsNet` (Lemmas.lean:18, over a route list in `localBest`'s fold) and
  `render_inj_list` (Lemmas.lean:251, over AS lists for the rendering's injectivity). Neither
  is over time, routers or distances.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` (Proof.lean:295), with `P` = `Iface`
  by role (Defs.lean:565). `Iface` is written by hand per role (e00, a0, core g, a g, e0, e p).
  It constrains the AS-path rendering (disjunctions of literal strings `pathsA*/C*/E*`,
  Defs.lean:30-537), the `down` community 65000:1 (absent going up, present at non-pod-0
  aggregation routers), no-advertise/no-export, admin 20, MED 0, `nonRouting`, `generated`, and
  at edge0_0 `receivedFrom = self` with an empty path. The literal strings are attribute
  values written into the predicate, the same pattern as the accepted guarded K12 VF trials.
  They are not route lists, and nothing is computed from the network.
- Symbolic converged predicates (Graph.lean:32-37): `conn` on main-RIB resolvability; `orig` on
  a connected dst route in the main RIB; `has` on a dst BGP best route that is active in main
  or self-originated. No computed route lists.
- Solver: `link_classes keeps : table` (Links.lean:16) proves every link condition. That covers
  all BGP links plus edge0_0's main-RIB exports (Defs.lean:645-659). The conditions are: keep
  the receiver's `Iface` with the sender's next hop on CB labels; deliver nothing on `dead`,
  core->a0 and aggr->core (Defs.lean:618-627). Edge0_0's redistribution is proved by
  `route_vc_prepare` + `crush` (`e00_redist_fits`, `e00_redist_some`, Origin.lean:78-97) on the
  literal policy, which equals the snapshot's by `rfl` (Origin.lean:46). WAN sessions import no
  dst route by the library's configuration check `rejectsNet` (Facts.lean:39).
- `native_decide` checks only structure. Facts.lean:19-88 covers the BGP process (no multipath,
  aggregates outside the block, `exportBgpFromBgpRib`), no OSPF/IS-IS, statics, generated or
  announced routes in the block, the WAN `rejectsNet`, add-path off, no self-loops, edge0_0's
  neighbors are a0, a connected base route covering each session's remote IP, edge0_0 alone
  has an in-block connected route, indices, `stepCheck`, size, the role of router 108, and
  edge0_0's origination literal. Origin.lean:50-57 checks snapshot size and hostname
  uniqueness. `cert_ok` is listed above. `vf_ok` (Valley.lean:164) checks that the
  interfaces' literal AS-path strings render back to themselves and that their tiers, from the
  topology's `tierOfAs`, go up and then down. It evaluates no route and no
  transfer/import/export. `decide` is used only on numerals and characters (Graph.lean:39,
  Lemmas.lean:140/153) and in `block`. None of these checks routes a link carries.
