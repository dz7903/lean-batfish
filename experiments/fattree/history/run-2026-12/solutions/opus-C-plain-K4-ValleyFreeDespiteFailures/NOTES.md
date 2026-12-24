# Notes: FatTree.Plain.K4.valley_free_despite_failures

start: Wed Dec  9 21:17:56 UTC 2026
done:  Wed Dec  9 22:11 UTC 2026 — `./check.sh trial plain 4 ValleyFreeDespiteFailures` passes
(comparator accepts; CB-graph found: `SystemCBGraph.eventuallyStable_chains`; axioms include
`Crush.crushSorry`; audit ok).

## Approach
CB-graph (`SystemCBGraph`, Graph.lean) with symbolic interfaces (`KeepsBlockP`, the block is
the destination prefix 10.0.0.0/24).

* Routers: aggr p_i = 2p+i, core c = 8+c, edge p_x = 12+2p+x. `dist v` = hop distance from
  edge0_0 (12). `Short v` = the literal renderings of the shortest AS paths to v.
* Interface `P v` (Defs.lean): for v ≠ 12 (`Learned`), a learned BGP route (weight 0, LP 100,
  origin mechanism learned, not generated, routing, communities without no-advertise /
  no-export, path contains 4200000200) with `dist v ≤ length`, and if `length = dist v`, the
  rendering is one of `Short v` and the path has no AS of a router at distance ≥ dist v
  (`NoFar`, boolean `containsAs` facts, which make the loop checks easy for the solver).
  For 12 (`Origin`): empty rendering, local (no BGP attributes, or received from self).
* Invariant (Inv.lean): `inv_update` by `step_blockP`; the link conditions come from
  `inv_vc` (VcInv.lean, `link_classes`, 64 links + 2 main-RIB links from edge0_0), origination
  at edge0_0 from `orig_fits` (VcOrigin.lean, `route_vc`); the rest are configuration checks.
* Predicates (Conv.lean): `Base v` (base routes in the main RIB, so next hops resolve) by a
  CB-root at every router; `Conv v` (every destination route in main/bgpBest has length
  `dist v`, and one is selected and exported) by a CB-root at 12 (`origin_conv`, needs own
  Base) and a CB-edge u→v for each link with dist v = dist u + 1 (`edge_conv`, needs own Base).
  - edge: `bgpCandidates_fits` shows all candidates are in `P v` and those received from u
    are shortest (carry VC `carry_vc`, VcCarry.lean, `link_classes`, 32 links; other links by
    `inv_vc` + distinct neighbor addresses); u's selected route is delivered (carry VC),
    exported (`exports_mem'`), resolved (Base) and becomes a candidate; selection by
    `selectBgp_dominant_of` with `dominates_short` (`dominates_vc`, solver).
  - root at 12: origination of the connected route (`orig_some`, route_vc), `localBest_exists`.
* Failures: `eventuallyStable_chains`, k = 1, chains found by `findChains` and checked by
  `chainsOk` (native_decide) for the 8 edge routers' `Conv`.
* Requirement (Final.lean): a selected route at an edge router is in `P` and shortest, so its
  rendering is a literal of `Short v`; `render_inv` (Render.lean) recovers the AS path from the
  rendering, and its tiers are checked by computation (topology + strings only).

## Uses of native_decide
Topology and configuration facts (Facts.lean): sizes, indices, configs = snapshot configs,
processes, sessions, prefix checks of tables (outside the block); the base (connected) routes'
literal attributes (admin 0 / metric 0 / not BGP; edge0_0's connected route for the
destination; a connected route covering each neighbor address) — configuration literals, no
route that a link carries. The chain certificates; strings ↔ AS-number lists and tiers of AS
numbers (Final.lean).

## Status
Complete. No sorry, no axioms beyond the allowed ones.
