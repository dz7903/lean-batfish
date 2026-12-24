verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K40-ReachDespiteFailures, 1258 lines).

- CB-graph: `graph : SystemCBGraph N.system (Quiet N) Idx {}` (Graph.lean:708), concluded by
  `(graph ...).eventuallyStable_chains` in `reach` (Graph.lean:759-767), instantiated as
  `FatTree.Plain.K40.reach_despite_failures` (Solution.lean:117-123) with k = 19 and F0 = F.
  Failures are handled by the CB-graph: targets `(v, iSel)` for every edge router, each with 20
  written-down chains (origin -> `aggr0_i` [-> `core<20i>` -> `aggr<p>_i`] -> target), checked
  pairwise link-disjoint by `chainsOk` under `native_decide` (`certs40`).
- The CB-graph is the argument: predicates `iConn` (main RIB resolves the sessions' peer
  addresses), `iOrig` (origin's main RIB holds its connected dst route), `iSel` (a BGP route for
  dst in `bgpBest`, and every BGP dst route in main/best is `Short`). Roots: `iConn` everywhere
  (`root_conn`), `iOrig` and `iSel` with own `[iOrig]` at the origin (`root_orig`, `root_sel`,
  redistribution of the connected route). Edges: `iSel -> iSel` with own `[iConn]` over every
  link from distance d to d+1 (`edge_sel`, Graph.lean:508). Obligations `inv_update`,
  `root_*`, `edge_sel` carry the proof.
- No induction of its own toward stability: no `induction` in the solution; the only recursion
  (Nets.lean `foldl_nets`) is over a list, for the folds `localBest`/`evictSameSource`.
- Symbolic interfaces: `Inv v = KeepsBlockP block (Iface (roleAt N v))`; `Iface`/`AttrOk`/
  `OriginOk` written by hand on attributes (protocol bgp, not generated, weight 0, local pref
  100, learned, no NO_ADVERTISE/NO_EXPORT, `containsAs` edge0_0's AS, length >= role distance,
  literal regex `Role.shape` when equal; origin: empty path). Roles and distances from
  hostnames by a literal table (`roleOfHost`, `Role.dist`), not computed route lists.
- Symbolic converged predicates: `Q` (Graph.lean:91) stated on attributes (`Short`, protocol,
  flags) and the routers' tables.
- Solver: every link condition by `link_classes` (Links40.lean): `keepVc` (keep, keepMain from
  the origin's main RIB, deliver; z3) and `throughVc` (a shortest route gets through; cvc5).
  Selection by `dominates_vc` (`dom_vc`, Graph.lean:502). The origin's redistribution (not a
  link) by `route_vc_prepare` on its literal policy (`originVc`).
- `native_decide` only on structure: `factsB` (indices, hostname bridge, no OSPF/IS-IS/
  statics/aggregates/announcements/external peers/add-path/multipath in the block,
  advertise-inactive, connected base routes covering the peer addresses, distinct peer
  addresses, base routes outside the block except the origin's connected route), `stepCheck`,
  origin's policy names, `chainsOk` certificates, and one literal fact in `originVc`
  (Solution.lean:61: `dst` against the redistribution policy's prefix list). No BGP route or
  link transfer is computed.
