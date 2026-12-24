# NOTES — FatTree.Plain.K4.reach

- start: Wed Dec  9 15:48 UTC 2026
- 16:26 UTC: `./check.sh trial plain 4 Reach` passes (comparator OK, CB-graph found, solver used).

## Status: PROVED

`FatTree.Plain.K4.reach` is proved in `Solution.lean` from a `SystemCBGraph`
(`Sol.cbGraph`), concluded with `SystemCBGraph.eventuallyStable`.

## Approach

Routers: `aggr<p>_<i>` = 2p+i, `core<c>` = 8+c, `edge<p>_<x>` = 12+2p+x; destination from
`edge0_0` (12). `dist v` = length of a shortest AS path at v; `reOf v` = regex of the renderings
of the shortest paths at v (Defs.lean).

- **Invariant** `Inv v = KeepsBlockP blk (Intf v)`, block = the destination prefix.
  `Intf 12` = connected route or own BGP route (`OwnBgp`: empty path, receivedFrom self,
  nonRouting). `Intf v` (v ≠ 12) = `Learned` (protocol bgp, weight 0, local pref 100, learned,
  no no-advertise/no-export community, path has edge0_0's AS (`HasOrigin`), nonRouting false)
  with (shortest path: regex ∧ length = dist v) ∨ length > dist v.
- **Converged predicates** (I = Bool): `false` = neighbors' addresses resolve in the main RIB
  (at 12: the connected route is in the main RIB); `true` = `QB`: selects a shortest path
  (`Sel`), which is active, and all its best paths / main routes for dst are shortest paths
  (at 12: selects its own route).
- **Roots**: `false` at every router (`root_false`, Graph.lean); `true` at edge0_0 with own
  `[false]` (`root_true12`, Root.lean). **Edges**: `true → true` over every link w→v with
  dist v = dist w + 1, own `[false]` (`edge_true`, Edge.lean). Connectivity by `native_decide`.
- **Solver**: all 98 link classes via `link_classes` (Keep.lean, ~45 s): interfaces kept
  (also edge0_0's main-RIB export), shortest paths delivered with next hop / receivedFrom.
  Selection: `Dominates (Intf v) (Sel v)` by `dominates_vc` (Edge.lean). Origination at
  edge0_0: `route_vc_prepare` + `crush` (Origin.lean).

## Files
Defs (definitions, table), Keep (solver VCs), Facts (structural native_decide checks), Links
(VCs → SendFitsP / delivery), Inv (BlockRouterP, inv_update), Origin, Step (shape of an update),
Model (localBest keeps each prefix; exports of self-originated best paths), Graph (Q, roots,
edges, root false), Root, Edge, Solution.

## Remarks for the reviewer
- `send_fits` (Links.lean) uses the library lemma `triple_bgp_none` for routes without BGP
  attributes (edge0_0's connected route over the BGP export path, which exports nothing); the
  solver pipeline stops with "simp made no progress" on that trivial branch. Its main-RIB export
  (`transferMain`) is proved by the solver (label (2, 12, v)).
- `native_decide` checks only structure: indices, hostnames, sizes, empty OSPF/IS-IS/static/
  aggregate parts, the base (connected/local) routes of the configurations (admin 0, forwarding,
  only edge0_0 has one in the block), next hops on connected /31s, distinct neighbor addresses,
  `stepCheck`, CB-graph connectivity, existence of the redistribution policy.
Wed Dec  9 16:28:13 UTC 2026
