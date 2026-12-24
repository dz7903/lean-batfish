# NOTES — FatTree.Open.K12.valley_free_despite_failures

**Status: proved.** `./check.sh trial open 12 ValleyFreeDespiteFailures` passes (audit,
comparator, CB-graph via `SystemCBGraph.eventuallyStable_chains`, solver axiom present).

## Approach

Block = the destination `10.0.0.0/24` only.

* `Defs.lean` — roles from hostnames (`e00` = edge0_0, `e0`, `e p`, `a0`, `a g`, `core g`).
  Symbolic interfaces `Iface` on route attributes: the AS-path rendering is one of a few
  literal strings (valley-free paths through pod 0), community `65000:1` (DOWN) absent going
  up / present going down, no `no-advertise`/`no-export`, distance 20, MED 0, routing, not
  generated; edge0_0: originated by itself (`receivedFrom = self`, empty path).
  A `LinkTable` of all 1728 link conditions (plus edge0_0's direct main-RIB export), labels by
  (sender role, receiver role): "dead" links deliver nothing, CB links deliver a route of the
  receiver's interface with the sender's address as next hop and no error.
* `Links.lean` — `link_classes` proves all 160 classes with the SMT solver (~60 s, 16 cores).
* `Facts.lean` — `native_decide` on topology/configuration only: no OSPF/IS-IS/statics/
  aggregates, no multipath, add-path off, `exportBgpFromBgpRib`, WAN imports reject the
  destination (`rejectsNet`, the library's configuration check), each BGP neighbor's address
  covered by a connected subnet (admin 0, metric 0), only edge0_0 has a connected route in the
  block, sessions are not self-loops, edge0_0's neighbors are pod-0 aggregation routers.
* `Origin.lean` — edge0_0's redistribution policy as a literal, equal to the snapshot's by
  `rfl`; its redistribution of a block route fits the interface / produces a route (`route_vc`).
* `Lemmas.lean` — generic: `localBest` keeps a route per network, export of kept best paths,
  main RIB keeps unbeaten routes, injectivity of `AsPath.render` on single-AS paths.
* `Proof.lean` — invariant `Inv v = KeepsBlockP block (Iface (roleOf v))`, `BlockRouterP` per
  router (link conditions from `keeps`), invariant kept by updates, best paths active in main.
* `Valley.lean` — interface AS paths listed; `native_decide` checks (on AS paths and topology
  only) each is valley-free at each router of its role; `valley`: interface ⇒ `ValleyFree`.
* `Graph.lean` — predicates `conn` (main RIB resolves neighbor addresses; root everywhere),
  `orig` (edge0_0's connected subnet in main; root), `has` (selects an advertised route for the
  destination; root at edge0_0 given `orig`, CB-edges along up-links from edge0_0 and down-links
  to edge routers, own `conn`). `SystemCBGraph` `G`; targets = `has` at all 72 edge routers;
  6 link-disjoint chains each (`findChains`, checked by `chainsOk` with k = 5);
  `eventuallyStable_chains` concludes.

Technical note: `attribute [local irreducible] network` is needed; otherwise elaborating
`network.routers[i]` makes Lean evaluate the network.

## Log
- 19:15 start, read library.
- 19:36 Defs + link_classes (all classes proved).
- 19:45 Lemmas.lean.
- 19:51 Facts/Origin.
- 19:57 Proof.lean (invariant).
- 20:01 Graph.lean (CB-graph), Solution.lean.
- 20:03 check.sh passes.
