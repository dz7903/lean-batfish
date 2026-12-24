# NOTES — FatTree.Irregular.K4.valley_free_despite_failures

Start: Thu Dec 10 11:10 UTC 2026. **Status: proved; `./check.sh trial irregular 4
ValleyFreeDespiteFailures` passes** (audit ok, comparator ok, uses
`SystemCBGraph.eventuallyStable_chains`, axioms include `Crush.crushSorry`).

## Approach

Modules, in dependency order:

- `Interfaces.lean`: the symbolic interfaces. `P u r` = `r.generated = false ∧ B u r`; `B u r`
  (for `u ≠ 12`) = routing route with BGP attributes `a` satisfying `A u a`; at `edge0_0` (12)
  also its connected route (no BGP attrs, protocol connected). `A u a` = no NO_ADVERTISE /
  NO_EXPORT, the AS-path rendering is one of the literal strings `strs u` (`RenderIn`, a
  disjunction of string equalities), and `C u a` (DOWN = 65000:1 present on aggregation routers
  of pods 1-3, absent at pod 0 and edge0_0; edge0_0's route has `receivedFrom = self`).
- `Links.lean`: `LinkTable` over all 32 BGP sessions, labels `(sender, receiver, kind)`:
  kind 0 keeps BGP routes in the receiver's interface, kind 1 keeps main-RIB routes (no BGP
  attrs), kind 2 delivers a route (with next hop = sender's address) over the links the
  destination takes (`wanted`). All 155 classes proved by `link_classes` (SMT), ~30 s.
- `Origin.lean`: redistribution at edge0_0 (keeps the interface; originates the connected
  route), by `route_vc`.
- `Basics.lean`: structural facts by `native_decide` (size, indices, configs = snapshot's,
  no OSPF/IS-IS/statics/aggregates/external peers/add-path, BGP process settings, and the
  connected routes: outside the block except edge0_0's 10.0.0.0/24, and a /31 connected route
  to each BGP neighbor). These mention configuration literals only (connected routes of the
  configs), not routes carried by links.
- `Invariant.lean`: `BlockRouterP` for every router (`send` from the link VCs, `origination`
  from `Origin`), hence `Inv v = KeepsBlockP blk (P v)` is kept by every update (`step_blockP`).
- `VF.lean`: a rendering of decimal numbers separated by spaces decodes to exactly one AS path
  (`decode`, via `List.splitOn_intercalate`); the tiers along each literal path are checked by
  `native_decide` (`strs_ok`) → every route of the interfaces is valley-free.
- `Moves.lean`: `exports_mem_keep` (export of an originated, inactive best path),
  `mem_mainRib_zero`, `localBest_network`, `bgpCandidates_orig`.
- `CB.lean`: converged predicates `Q v 0` (sends a best path for dst), `Q v 1` (neighbors'
  next hops resolve), `Q 12 2` (edge0_0's main RIB has its connected dst route); the
  root/edge verification conditions (`conn_update`, `base_update`, `sel12_update`,
  `edge_update`).
- `Graph.lean`: the `SystemCBGraph`; `chains_ok`: every edge router's `Q v 0` ends 2
  link-disjoint chains (`findChains`, checked by `chainsOk` with `native_decide`).
- `Solution.lean`: `eventuallyStable_chains` with `F₀ = F` (≤ 1 link), failed links
  `bothWays F`; the requirement follows from `Inv` (valley-free) and `Q v 0` (selection).

## Milestones
- 11:24 link VCs all proved by the solver.
- 11:38 invariant, valley-freeness of every interface route, route-movement lemmas.
- 11:41 CB-graph and the theorem proved; check.sh passes.
