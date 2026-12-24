# NOTES — FatTree.Plain.K12.reach_despite_failures

## Approach

A `SystemCBGraph` of `network.system` (Solution.lean), concluded with
`SystemCBGraph.eventuallyStable_chains` with `k = 5`: every edge router's target predicate ends
6 pairwise link-disjoint chains (certificates found by the library's `findChains`, checked by
`native_decide` in Graph.lean), so any 5 failed links (both directions) leave one.

* **Invariant** (`Inv`, Updates.lean): `KeepsBlockP (· == dst) (Iface (dist v))`, where
  `dist v` is the hop distance of `v` from `edge0_0` (0,1,2,3,4) and `Iface d r` (Defs.lean)
  is a predicate on attributes: either the origin's connected route (`bgp = none`, `d = 0`) or
  a BGP route with local preference 100, protocol bgp, not generated, AS-path length ≥ d,
  empty path renders as "", non-empty paths are learned with weight 0, and the short paths
  are described by regexes on the rendering: length 1 ⇒ `^4200000200$`, length 2 ⇒
  `^(origin|aggr0_*) 4200000200$`, length 3 ⇒ `^(pod 0 or core) (origin|aggr0_*) 4200000200$`.
  (k-th AS from the end belongs to a router at distance ≤ k-1.)
* **CB predicates** (`Qp`): `conn` (main RIB resolves every neighbor address and contains the
  base routes of distance 0/metric 0; a free root) and `lvl d` (every destination route in the
  main RIB and best paths has ≤ d ASes, and a BGP best path for the destination exists).
* **Roots**: `conn` of every router; `lvl 0` of `edge0_0` (own: `conn`).
  **Edges**: over every link from distance d to d+1, `lvl d → lvl (d+1)`, own `conn`.
* **Link VCs by the solver** (Vcs.lean, `link_classes`): `invTable` (every link keeps the
  interfaces and records `receivedFrom`/next hop = the session's remote IP; also the origin's
  main-RIB export) and `delTable` (every link one hop further delivers a route, one AS longer;
  `smt.classes.ids false`, one class per link, so the receiver's AS is a literal for the
  loop check). Origin's redistribution: `route_vc` on the literal policy (Origin.lean; the
  literal is checked equal to the snapshot's by kernel `rfl`).
* Non-route facts (sessions, base routes' prefixes/flags, process settings, distances) are
  one `native_decide` (Facts.lean), turned into `RF` (RouterFacts.lean).

## Status

**Done.** `./check.sh trial plain 12 ReachDespiteFailures` passes: audit ok, comparator accepts
(axioms propext, Quot.sound, Classical.choice, Crush.crushSorry + native_decide aux), the
theorem depends on `SystemCBGraph.eventuallyStable_chains`, and on the solver.

Modules: Defs (distances, regexes, interfaces, link tables), Facts/RouterFacts (structural
facts by one native_decide), Graph (CB roots/edges, chain certificates), Updates (Inv, Conn,
Lvl, step helpers), MainRib, LocalBest, LinkLemmas (link facts from the VC tables), Edge
(CB-edge), Origin (redistribution VCs, route_vc), OriginStep (origin root), Proofs (the four
conditions), VcsInv/VcsDel (link_classes, z3), Solution.

Trust notes for the hand review: route facts come only from the solver (link_classes /
route_vc); native_decide is used on sessions, configured base routes, process settings,
distances, chain certificates; the origin's redistribution policy is pasted as a literal and
checked equal to the snapshot's by kernel `rfl`.

## Log (UTC)

- 14:13 start, read library.
- ~14:35 link_classes experiments: most invariant classes proved by z3; R3 simplified, finer
  labels for senders at distance ≤ 1, timeout 150 s.
- 14:40 Facts/Graph (chain certificates) and the Solution skeleton build.
- 14:57 inv_update (but origination), conn_update.
- 15:07 edge_update.
- 15:15 origin redistribution VCs (route_vc).
- 15:22 origin_update: all update lemmas proved; waiting for Vcs.lean.
- 15:26 first delOk run: many z3 timeouts. Cause: the interface did not exclude routes with
  the no-advertise/no-export communities, which pre-export drops, so "a route is delivered"
  was false for them. Added both to IfaceB (transfers clear communities: sendCommunity off).
  Sample classes now prove in seconds. Vcs split into VcsInv/VcsDel; rerun at 15:27.
- 15:38: VcsInv (9 s) and VcsDel (~870 classes, 294 s) proved by z3; the whole
  Solution builds with no sorry. Running ./check.sh.
- 15:39: check.sh passes.
