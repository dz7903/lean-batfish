# Notes: FatTree.Irregular.K4.reach

date: Thu Dec 10 07:32 UTC 2026 — started.
date: (between 07:32 and 07:46 UTC) — Universe.lean, Lemmas.lean, then Graph.lean milestones below.
date: Thu Dec 10 07:46 UTC 2026 — **done**: `./check.sh trial irregular 4 Reach` passes (comparator
accepts it; uses-cbgraph finds `SystemCBGraph.eventuallyStable`).

## Status
Fully proved, with no `sorry`. The theorem is concluded from
`SystemCBGraph.eventuallyStable` applied to the CB-graph `Proof.graph`. Nothing else argues
about time, runs or distances.

## Approach
`SystemCBGraph network.system (Quiet network) Nat {}` (`Graph.lean`):

* **Invariant** `Inv v x`: `KeepsBlock blkA (UA v) x ∧ KeepsBlock blkB (UB v) x`. `blkA` is the
  destination, `blkB` the /31 link prefixes. `UA`/`UB` (`Universe.lean`) are finite lists of
  routes, computed as the fixpoint of a closure (base routes, redistribution, export+import over
  every session). The library's `step_block` keeps the invariant, given
  `Network.blockRouterCheck` (checked by `native_decide`).
* **Predicates**: `Q v 0 = Conn v`: the main RIB resolves every neighbor address (`NH`) and holds
  the router's connected route for the destination, if it has one. `Q v 1 = Has v`: some best
  path for the destination is either the router's own (receivedFrom self, with
  exportBgpFromBgpRib) or active in its main RIB; at edge0_0 it is also non-routing (`sel`).
* **Roots**: `Conn` for every router (own = []), proved from `mainRib_nonempty` plus the block
  invariant: every /31 route the router can hold is forwarding, and at edge0_0 the only routing
  route for the destination is the connected one. `Has` at edge0_0 (own = [Conn]): it
  redistributes its connected route (`bgpCandidates_originated`, `localBest_network`,
  `selectBgp_nonempty`). Its candidates for the destination are non-routing, by provenance
  (`origin_nonRouting`: none is imported, by `received_fits` with an empty U), so they are its
  own.
* **Edges** u→v (own = [Conn v]) for every link where every route for the destination that
  u can hold (and send) is exported and imported, with a next hop among v's neighbors
  (`linkOk`). The export reaches v (`exports_mem_keep`), and the import is a candidate
  (`bgpCandidates_mem`), so v selects a route. That route is active: `step_main_block` shows
  that the only routing route offered to the main RIB for the destination is the BGP best path
  (no multipath, `selectBgp_best_unique`).
* `Connected` for `Has` of every router is checked by computation (`connected`, `native_decide`).

Files: `Universe.lean` (UA/UB), `Checks.lean` (Boolean per-router checks), `Lemmas.lean`
(generic semantics lemmas), `Graph.lean` (CB-graph and its verification conditions),
`Solution.lean` (the theorem).
