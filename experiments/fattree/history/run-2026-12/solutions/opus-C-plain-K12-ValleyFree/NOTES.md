# Notes: FatTree.Plain.K12.valley_free

Status: **proved**. `./check.sh trial plain 12 ValleyFree` passes: comparator accepts the
theorem (axioms propext, Quot.sound, Classical.choice, Crush.crushSorry, native_decide
auxiliaries), the proof goes through `SystemCBGraph.eventuallyStable`, and it uses the solver.

## Timeline
- Thu Dec 10 16:38 UTC 2026 — start.
- 17:00 — all link conditions proved by `link_classes` (16 classes, z3, ~10 s).
- 17:24 — invariant conditions `BlockRouterP` for every router.
- 17:38 — CB-edges (`edge_core`); 17:57 — CB-root at edge0_0 (`e00_root`).
- 18:05 — assembly, valley-free derivation, `Solution.lean` builds; `check.sh` passes.

## Approach
Routers fall into six roles by hostname (`Defs.lean`): edge0_0 (`e00`, distance 0),
aggregation routers of pod 0 (`a0`, 1), other edge routers of pod 0 (`e0`, 2), cores (`c`, 2),
aggregation routers of other pods (`ap`, 3), edge routers of other pods (`ep`, 4). The distance
is the length of the shortest AS path from edge0_0.

- **Interfaces** (`Iface`, symbolic, used through `KeepsBlockP` with block = {dst}): for every
  router but edge0_0, a learned eBGP route (weight 0, local pref 100, admin 20, MED 0, not
  generated, mechanism learned, no NO_ADVERTISE/NO_EXPORT), AS-path length ≥ distance, rendering
  ends with edge0_0's AS (`(^| )4200000200$`), and, when the length equals the distance, the
  rendering matches the shape of a valley-free shortest path (`reA0`, `reE0`, `reAp`, `reEp`).
  edge0_0: its connected route, the route it originates (empty path, weight 32768, received
  from itself, non-routing), or routes back from neighbors (weight 0, length ≥ 2, from a peer).
- **Link conditions** (`LinksVc.lean`): one `LinkTable`, labels (deliver?, main?, sender role,
  receiver role); "keep" (transfer stays in the receiver's interface, records the sender's
  address), "deliver" (a shortest route of the sender gives a shortest route at the receiver,
  next hop = the sender's address, no error), "main" (edge0_0's export of main-RIB routes).
  All proved by `link_classes` with the solver.
- **Invariant** (`Invariant.lean`, `RouterConds.lean`, `Origin.lean`): `BlockRouterP` for every
  router; configuration facts by `native_decide` (no routes but the configurations' base
  routes); the bridge router config = snapshot config (`config_eq`); origination at edge0_0 by
  `route_vc` + crush (`origin_vc`, stated for any configuration with
  `useOutputAttributesFor c = false`, because `route_vc` on `configAt snapshot 108` itself gave a
  kernel type mismatch; the policy literal is checked equal to the snapshot's by `rfl`).
- **CB-graph** (`CBBase.lean`, `Edge.lean`, `Root.lean`, `CB.lean`): indices `conn` (the main
  RIB holds the connected routes, active — a root for every router) and `dst` (`DstQ`: every
  best path and main-RIB route for dst has length ≤ distance, and the router selects one it
  exports). Root: edge0_0 with own `conn` (its originated route survives `localBest` and
  `evictSameSource` and wins by weight). Edges: over every link from a neighbor one closer, with
  own `conn` (next hops resolve). The edge proof: delivery by `linksOk`, per-source fitness of
  the candidates (`bgpCandidates_fits`), selection by `selectBgp_dominant_of` with
  `Dominates` proved by `dominates_vc` (solver), main RIB by `step_main_blockP`.
  Connectivity: `native_decide` on `closure rootsL edgesL 8`.
- **Requirement** (`Parse.lean`, `ParseStr.lean`, `Final.lean`): a selected route of an edge
  router has length = distance, so its rendering matches the shape regex; cvc5 (via crush)
  turns the regex into the decimal strings at each position (`ep_strings`, `e0_strings`, and
  `ep_long`/`e0_long` exclude longer paths); `seg_single` and `strTierOk` (computation on the
  strings and the topology) give the AS numbers and their tiers; `pathTiers` is then
  [0,1,2,1,0] (other pods), [0,1,0] (pod 0) or [0] (edge0_0).

## Points a reader may want to check against the rules
- `ConnQ` mentions the configuration's base (connected) routes: "every base route with distance
  0, metric 0 is in the main RIB and active". It is a statement about the router's table and
  the configuration, not a computed list of routes for the destination.
- `native_decide` facts: configuration/topology facts (`allFacts`, `hostFacts`, `edgeFacts`,
  `e00Base_ok` — these read the base routes of the configurations, i.e. configuration
  literals), `stepCheck`, `useOutput_e00`, `dst_mem` (a prefix space contains dst),
  `strTierOk` (AS strings → tiers), `edgeRolesOk`, `allConnected` (CB connectivity).
- Selection at edge0_0 is proved by hand (weight 32768 vs 0, `prefCmp_of_beats`); selection at
  the other routers by the solver (`dom_iface`).
