# Notes: FatTree.Irregular.K4.reach

date: Thu Dec 10 07:47 UTC 2026 — start
date: Thu Dec 10 08:20 UTC 2026 — link VCs (keep + deliver) proved by link_classes
date: Thu Dec 10 08:33 UTC 2026 — full proof builds (first with `smt.classes.checked`, which
  left no solver call: rejected by `uses-solver.sh`)
date: Thu Dec 10 08:37 UTC 2026 — link_classes back in the default (solver) mode;
  `./check.sh trial irregular 4 Reach` passes: audit ok, comparator ok, CB-graph found,
  `Crush.crushSorry` among the axioms.

## Status
**Proved.** `FatTree.Irregular.K4.reach` in `Solution.lean`, no `sorry`.

## Approach
- Topology: 20 routers, router `i` has the snapshot's `i`-th configuration (checked via
  `config_eq_of_hostname`). The absent link of irregular K4 is core1–aggr1_0; aggr1_0 hangs off
  core0 only, so every router still has a path from edge0_0.
- Block: the destination 10.0.0.0/24. Interfaces by role (`Defs.lean`, predicates on attributes):
  `edge0_0`: its connected route, or its originated BGP route (non-routing, empty path, no DOWN);
  `a0` (aggr0_*): path regex `^4200000200$`, no DOWN;
  `core`: path `^(4200000100|4200000101 ×4) 4200000200$`, no DOWN;
  `ap` (aggr of pods 1–3): path `^420010000[0-3] (…) 4200000200$`, DOWN (65000:1);
  `edge` (other edges): any BGP route.
  Every BGP interface also says: not generated, no NO_ADVERTISE / NO_EXPORT (else pre-export drops
  the route and delivery fails — the first delivery attempt failed on exactly that).
- Link conditions (`Links.lean`), both by `link_classes` with the solver:
  `keepTable`: every session (64) + the 2 main-RIB exports of edge0_0: what is delivered is a BGP
  route of the receiver's role. `deliverTable`: the 19 sessions of the CB-edges: a route of the
  sender's role is delivered, with next hop the sender's address.
  `redist12` (`Redist.lean`, `route_vc`): edge0_0's redistribution of its connected route gives
  its BGP route.
- Invariant: `KeepsBlockP block (P v) ∧ AllFwd` (`step_blockP` with `BlockRouterP`, `step_fwd`).
- CB-graph (`CB.lean`, `SystemCBGraph`), predicates `conn` (main RIB resolves the neighbours'
  addresses; at edge0_0 also holds a routing dst route) and `sel` (a best path for dst in the BGP
  part of the role's interface). Roots: `conn` everywhere (connected routes), `sel` at edge0_0
  (own `conn`: originates). Edges `sel → sel` along a spanning tree (`cbLinks`), own `conn`.
  Conclusion via `SystemCBGraph.eventuallyStable`; connectivity by `native_decide`.
- Own lemmas (`Lemmas.lean`): `exports_mem_adv` (sessions advertise inactive routes, so no
  activity condition is needed), `localBest_network`, `bgpCandidates_originated`.
- `native_decide` (`Facts.lean`, `CB.lean`) checks only topology/configuration facts: indices,
  hostnames, sessions' flags, processes, that configured (connected/static/generated) routes are
  outside the block except edge0_0's connected dst route, connected routes for the neighbours'
  /31s, `stepCheck`, the BGP process / origination list / policy name of edge0_0, the CB-graph
  edges and connectivity.

## Pitfalls met
- `^$` as a regex fails `anchorsSafe` (kernel error); the empty path is stated as `render = ""`.
- A wrong (too narrow) `reAP` made VCs false: the solver timed out instead of answering `sat`.
- `smt.classes.checked` proves everything without the solver, which `uses-solver.sh` rejects.
