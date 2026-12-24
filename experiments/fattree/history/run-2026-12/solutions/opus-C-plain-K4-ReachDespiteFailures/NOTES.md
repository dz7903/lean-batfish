# NOTES — FatTree.Plain.K4.reach_despite_failures

Started: Wed Dec  9 17:17:43 UTC 2026
Finished: Wed Dec  9 17:55 UTC 2026 — `./check.sh trial plain 4 ReachDespiteFailures` passes
(audit ok, comparator ok, CB-graph found: `SystemCBGraph.eventuallyStable_chains`, uses the
solver). A clean rebuild of the trial folder in the sandbox passes too (about 1 min).

## Status: proved, no sorry.

## Approach
- Block: the destination prefix 10.0.0.0/24 (`blk`). `dist v` = BGP hops from edge0_0
  (router 12): aggr0_* 1, edge0_1 and cores 2, other aggregation routers 3, other edge routers 4.
- Interfaces (`Defs.lean`, `Iface D`), predicates on attributes, used through `KeepsBlockP`:
  at D ≥ 1, a learned eBGP route (protocol bgp, not generated), weight 0, local pref 100, no
  no-advertise/no-export, AS-path length ≥ D, containing 4200000200 (`containsAs`), and if its
  length is exactly D, its rendering matches `shape D` (a regex: one AS of each distance
  below D, in order). At edge0_0: its connected route (`Conn`) or its own route (`Own`: empty
  path, non-routing).
- Invariant `Inv v`: `KeepsBlockP blk (Iface (dist v))` and `AllFwd` (all routes forwarding),
  kept by `step_blockP` + `step_fwd` (`Proof.lean`, `inv_step`).
- Converged predicates (`Graph.lean`), on tables and attributes:
  `Sel v` (0): some best path for dst with BGP attributes, and every main/best route for dst
  is `Short (dist v)` (interface + length ≤ dist v); `Res v` (1): the neighbors' addresses
  resolve in the main RIB; `CMain` (2): edge0_0's main RIB has its connected route.
- CB-roots: `Res v` (free, every router), `CMain` at edge0_0 (free), `Sel` at edge0_0 (own
  `CMain`). CB-edges: `Sel u → Sel v` over every link with dist v = dist u + 1, own `Res v`.
  The CB-edge (`sel_edge_update`): all candidates fit `Iface` and those received from `u` are
  shortest (`bgpCandidates_fits` with per-sender predicates and the receivedFrom address); u's
  selected route is delivered (`vc_deliver`, `exports_mem_adv`, `bgpCandidates_mem`); the
  shortest route dominates (`selectBgp_dominant_of` + `dominates`), and the main RIB's routes
  for dst are best paths.
- Fault tolerance: two link-disjoint chains to every edge router (via aggr0_0 / aggr0_1),
  found by `findChains` and checked by `chainsOk` under `native_decide`; the theorem follows
  from `SystemCBGraph.eventuallyStable_chains` with k = 1.

## Solver side (`Vcs.lean`)
- `link_classes` on the table of links (`Defs.lean`): labels (dist sender, dist receiver,
  kind) with kind 0 = invariant (z3, classes), 1 = delivery (cvc5; for 3→4 the identifiers are
  left concrete, `smt.classes.ids false`, else the solver times out), 2 = the direct main-RIB
  export of edge0_0's connected route (needed by `SendFitsP`).
- `redist_vc`: redistribution of the connected route gives `Own` (route_vc_prepare; the goals
  close by simp).
- `dominates`: `Dominates (Iface D) (Short D)` for D = 1..4 by `dominates_vc` (solver).

## native_decide (no route-level facts)
network size, per-router configuration checks (`routerOk`: index, processes, no OSPF/IS-IS,
no announcements/aggregates/statics in the block, link session flags, which base (connected)
routes lie in the block and the connected /31 per link, distinct neighbor addresses),
hostnames (`hostOk`), `stepCheck`, the redistribution policy's existence, chain certificates.

## Files
Defs.lean (interfaces, link table), Vcs.lean (solver), Lemmas.lean (generic lemmas: export
with advertise-inactive, localBest keeps a route per network, redistributed routes are
candidates), Proof.lean (facts, link VCs, invariant), Graph.lean (predicates, roots, edge),
Solution.lean (CB-graph and theorem).
