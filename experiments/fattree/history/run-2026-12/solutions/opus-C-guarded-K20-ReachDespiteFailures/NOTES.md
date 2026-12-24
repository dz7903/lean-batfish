# Notes: FatTree.Guarded.K20.reach_despite_failures

## Status
**Proved.** `./check.sh trial guarded 20 ReachDespiteFailures` passes (audit, comparator,
uses-cbgraph, uses-solver). Axioms: propext, Classical.choice, Quot.sound, Crush.crushSorry
(+ native_decide auxiliaries).

## Approach
- `Iface.lean`: block = {dst}; symbolic interfaces by role (hostname): edge0_0 (P0: not
  generated, empty path, no 65000:1, no NO_ADVERTISE/NO_EXPORT), other edges (P1: BGP route,
  routing), aggr pod 0 (P2: no DOWN, path `^4200000200$`), other aggrs (P3: DOWN, path core +
  aggr0 + edge0_0), cores (P4: no DOWN, path aggr0 (x1 or x4 for the drained aggr0_1) +
  edge0_0). Link tables' pre/postconditions (`KeepPost` with `R`, where edge0_0 receives
  nothing; `GivePost`: a route with next hop = session remote IP and network dst).
- `K20Tables.lean`: `link_classes` proves the keep table (all 8000 links), the main-RIB
  table (edge0_0's connected route, transferMain) and the give table (links of the CB-graph).
- `K20Orig.lean`: edge0_0's redistribution, by `route_vc` + crush (for any config/process
  agreeing on router id, admin cost, useOutputAttributes; the policy from the snapshot literal).
- `Glue.lean`: generic over a network with `Facts`: BlockRouterP for every router, so
  `step_blockP` keeps the invariant; CB-roots (resolution of neighbor addresses, connected
  routes in main RIB, edge0_0 originates) and CB-edges (sender's best route exported, delivered
  by the give VC, resolves, selected, active in main RIB).
- `CB.lean`: the `SystemCBGraph`; conclusion by `eventuallyStable_chains` with k = 9; chain
  certificates found by `findChains` (10 per edge router) and checked by `chainsOk`.
- `K20Facts.lean`: structural native_decide checks (indices, hostnames, connected /31s,
  no OSPF/IS-IS/aggregates/multipath/add-path/peers outside, edge0_0's process) and the Facts.

## Log
- 18:37 start.
- 18:46 keep table proved on k4; 18:52 all three tables on k20 (30 s).
- ~19:05 Glue + CB compile; 19:10 edge0_0 redistribution VCs (kernel could not check
  closed terms over `network` (Network.build), so VCs are stated over snapshot literals and
  abstract config/process with hypotheses).
- Mon Dec 21 19:14:08 UTC 2026: Solution builds and check.sh passes.
