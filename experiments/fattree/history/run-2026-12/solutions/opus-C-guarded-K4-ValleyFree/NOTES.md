# NOTES — FatTree.Guarded.K4.valley_free

- start: Thu Dec 10 00:26:56 UTC 2026
- done:  Thu Dec 10 ~00:58 UTC 2026 (by the sandbox clock) — `./check.sh trial guarded 4 ValleyFree`
  passes: "Your solution is okay!", CB-graph found (`SystemCBGraph.eventuallyStable`), axioms
  include `Crush.crushSorry`.

## Status
**Proved**, no sorry. Nothing remains.

## Approach
Block = the destination prefix 10.0.0.0/24 (`VF.block`).

- **Interfaces** (`Iface.lean`, `P i r`): predicates on attributes — the AS path's rendering
  is one of a few literal strings per router (the valley-free paths of the guarded fabric; e.g.
  core2: `"4200000101 ×4 4200000200"` because aggr0_1 is drained), the community DOWN (65000:1)
  absent going up / present going down, no NO_ADVERTISE/NO_EXPORT, `generated = false`, and
  `nonRouting = false` (other routers) / `receivedFrom = self` (edge0_0, index 12).
- **Link conditions** (`Links.lean`): one `LinkTable` with labels (kind, sender, receiver):
  `keep` (64 links: transfer of a BGP route of `P sender` lands in `P receiver` with BGP attrs),
  `keepMain` (2 links: edge0_0's connected route exported directly), `deliver` (19 links of the
  tree `deliverPairs`: the transfer gives a route whose next hop is the sender's address).
  All 85 proved by one `link_classes` (solver), ~10 s.
- **Origination at edge0_0** (`Origin.lean`): `route_vc_prepare [Bgp.redistribute, ...]` then
  `crush`: keeps the interface, and delivers a route from the connected route.
- **Invariant** (`Inv.lean`): `KeepsBlockP block (P i)`, kept by `step_blockP`; `BlockRouterP`'s
  route conditions from the above, the rest from structure facts.
- **Structure facts** (`Facts.lean`): native_decide on topology/configuration literals only
  (indices, sessions, empty OSPF/IS-IS/statics/aggregates, multipath off, connected /31 of each
  session, edge0_0's connected route to the destination, router configs = snapshot configs).
- **CB-graph** (`Graph.lean`, `Solution.lean`): index `Bool`. `Q v false`: neighbors' addresses
  resolve in the main RIB (+ edge0_0's main RIB has its connected dst route). `Q v true`: the router
  selects a dst route with BGP attrs, active in its main RIB or self-originated (so it is exported).
  Roots: every router → `false`; edge0_0 (own `false`) → `true`. Edges along `deliverPairs`
  (own `false`). Connectivity by `native_decide` on `connected`.
- **Valley-free** (`Decode.lean`): a rendering of decimal AS numbers determines the AS path
  (`render_words`), and the tiers of each allowed path are checked by `native_decide` (on AS
  numbers and topology only); so every route of an interface is valley-free (`vf_of_P₀`).
