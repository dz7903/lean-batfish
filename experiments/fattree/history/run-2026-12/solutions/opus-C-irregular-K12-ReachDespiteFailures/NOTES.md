# NOTES — FatTree.Irregular.K12.reach_despite_failures

date: Sat Dec 19 00:51 UTC 2026 — start
date: Sat Dec 19 01:41 UTC 2026 — all link conditions proved by the solver
date: Sat Dec 19 01:52 UTC 2026 — full proof builds
date: Sat Dec 19 01:54 UTC 2026 — `./check.sh trial irregular 12 ReachDespiteFailures` passes
  (audit ok, comparator ok, uses-cbgraph ok, uses-solver ok), also after a clean rebuild of
  the trial modules (~2.5 min).

## Status: PROVED

## Approach

Block = the destination prefix `10.0.0.0/24` only. Roles (`Defs.lean`): `E00` = edge0_0 (the
origin), `A0` = aggregation routers of pod 0, `C` = cores, `A` = other aggregation routers,
`E` = other edge routers.

**Invariant** (`Inv.lean`): `KeepsBlockP block (P i)` with `P i = Iface (role i)`, symbolic
interfaces on attributes:
- E00: AS path renders `""`, no `65000:1`, no NO_ADVERTISE/NO_EXPORT, not generated;
- A0: path `"4200000200"`, no `65000:1`, clean, BGP, not generated;
- C: path matches `reC` (`aggr0_i edge0_0`, or aggr0_1 prepended 3 times), no `65000:1`, ...;
- A: path matches `reA` (a core before), has `65000:1`, ...;
- E: BGP, not generated.
Kept by every update via `step_blockP`; the router conditions `BlockRouterP` come from:
the solver for every BGP link (`Links.lean`, `link_classes` over all 1694 sessions + the 6
main-RIB exports of edge0_0; ~200 classes), the solver for edge0_0's redistribution
(`Origin.lean`, `route_vc` + `crush`), and structural checks (`Check.lean`/`Facts.lean`).

**CB-graph** (`Graph.lean`, `Main.lean`), a `SystemCBGraph`, indices `Idx = nh | sel`:
- `Q v nh`: the main RIB resolves every BGP neighbor's address (and, at edge0_0, holds a
  connected route for the destination without BGP attributes) — a free root for every router
  (connected routes, distance 0, always enter the main RIB);
- `Q v sel`: the router selects a BGP route for the destination (with BGP attributes);
- root `edge0_0 sel` (own `nh`): its connected route is redistributed (solver), gives a
  candidate, `selectBgp_nonempty`;
- edge `u → v` for every session whose roles `delivers` (E00→A0, A0→C, C→A, A→E, A0→E),
  own `nh`: the solver's delivery condition (`Post` = some route, next hop = the neighbor's
  address, within the receiver's interface), `exports_mem_inactive` (sessions advertise
  inactive routes), `bgpCandidates_mem`, `selectBgp_nonempty`.
- Conclusion by `SystemCBGraph.eventuallyStable_chains` with k = 5: `findChains` certificate,
  checked by `native_decide` (`chains_ok`): 6 link-disjoint chains to every edge router's `sel`.

## Uses of native_decide (no BGP route involved)
- `stepCheck` (updates never fail), router indices, configurations = snapshot's (hostnames,
  `uniqueHost`), processes (no OSPF/IS-IS, no aggregates/announcements/external peers),
  session flags (no add-path, advertise-inactive), sender ≠ receiver;
- the routers' connected routes from their interface configuration: outside the destination
  except edge0_0's own subnet, and a connected route (distance 0) covering each BGP neighbor's
  address (topology);
- edge0_0's redistribution policy name and existence;
- `chains_ok`: the CB-graph's chain certificates.

## Lessons on the library
- `link_classes` with `net := some dst` breaks on links whose residual is trivially `none`
  (`simp made no progress`): use `net := none` and put `r.network = dst` in `Pre`.
- `Pre` must exclude `bgp = none` for non-main links (use `triple_bgp_none` for those);
  unfold `Route.asPath`, `Route.communities`, `Option.map_some/none`, `containsAs_nil`.
- Interfaces must exclude NO_ADVERTISE/NO_EXPORT for delivery; aggr0_1 prepends 3 times.
- `attribute [local irreducible] network` avoids whnf timeouts on `network.routers[i]`.
