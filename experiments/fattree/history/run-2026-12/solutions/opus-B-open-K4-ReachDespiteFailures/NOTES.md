# NOTES: FatTree.Open.K4.reach_despite_failures

Started: Thu Dec 10 03:47:34 UTC 2026. Finished: Thu Dec 10 04:07:38 UTC 2026.

## Status
**Proved.** `./check.sh trial open 4 ReachDespiteFailures` passes: comparator accepts it,
and it depends on `SystemCBGraph.eventuallyStable_chains`. No sorry, no axioms. The checks
use native_decide.

## Approach
A `SystemCBGraph` of `network.system` (`Sol.G`, Solution.lean) with `empty = {}`. The
conclusion comes from `SystemCBGraph.eventuallyStable_chains` with k = 1: each edge router's
`has` predicate ends 2 link-disjoint chains (found by `findChains`, checked by `chainsOk` with
native_decide in `Sol.chains_ok`). There is no separate induction over time, routers or
distance.

* **Invariant** `Inv v X := KeepsBlock (· == dst) (U v) X ∧ AllFwd X`. `U v` (Data.lean) is the
  finite closure of the routes for dst, computed by iteration. `Network.blockRouterCheck`
  checks it with empty menus, so `step_block` keeps the invariant.
  - The WAN may announce dst. Input.lean shows that the update is the same once those
    announcements are dropped (`step_filter`). The reason is that every core's FROM-WAN
    starts with `if match INTERNAL then return false` (`wanShape`, checked natively), and
    `process_rejected` (Wan.lean) proves that such a policy accepts nothing for dst.
  - `AllFwd` comes from `step_fwd`.
* **Predicates** (CB.lean):
  - `conn`: the main RIB is a `mainRib` with a route for each connected prefix. It is a
    root at every router.
  - `has`: a best route for dst that the router exports (it is active or locally
    originated) and that has admin ≥ 20 when it is routing.
* **Roots**: `conn` at every router. `has` at edge0_0, which needs its own `conn`
  (`root_e00`: what it originates is a candidate (`localBest_net`), and
  `bgpCandidates_admin` rules out the connected route).
* **Edges** (32): `has` at the sender gives `has` at the receiver, which needs its own
  `conn`. They are the links where `edgeOkB` checks natively that every route in U at the
  sender is exported and imported with a next hop that resolves (`edge_has`,
  `has_of_cand`; `step_main_block` makes the selected route active).
* **Requirement**: edge routers select a route because of `has`. FromOrigin holds because
  every dst route in U is FromOrigin (`check_origin`).

## Files
Wan.lean (policy lemma), Input.lean (input filtering), Lemmas.lean (generic update facts),
Data.lean (U), Graph.lean (CB-graph lists, native checks), CB.lean (verification
conditions), Solution.lean (graph and theorem).

## Log
- 04:01: Wan, Input and Lemmas proved.
- 04:04: Graph and CB proved (invariant, conn root, edge0_0 root).
- 04:06: edge lemma and assembly done; check.sh passes.
