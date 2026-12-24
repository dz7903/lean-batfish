# NOTES — FatTree.Plain.K12.valley_free_despite_failures

**Status: proved.** `./check.sh trial plain 12 ValleyFreeDespiteFailures` passes (comparator OK,
CB-graph `SystemCBGraph.eventuallyStable_chains` found, axioms include `Crush.crushSorry`).
A clean build of the folder takes about 1 minute.

## Timeline
- 02:14 start; read CBGraph and Smt libraries.
- 02:23 keep conditions of all 1734 links proved by `link_classes` (11 classes, ~2 s).
- 02:50 delivery conditions proved (two tables, z3 + cvc5).
- 03:0x invariant (`Inv.lean`), one-update lemmas (`Step.lean`, `CB.lean`), valley-freeness
  (`Valley.lean`, `Tokens.lean`).
- 03:17 `Solution.lean` assembled; check passes. 03:21 `Qbase` restated on attributes, recheck OK.

## Approach
- **Kinds** (`Defs.lean`): routers by place relative to the origin `edge0_0` (index 108): `e0`,
  `a0` (aggr of pod 0), `e0x` (other edges of pod 0), `c` (cores), `ap`, `ep` (aggr / edges of
  other pods). Distance from `edge0_0`: 0,1,2,2,3,4.
- **Interfaces** (`Pk`, used through `KeepsBlockP` with block = the destination prefix): for
  `k ≠ e0`: BGP route, protocol bgp, not generated, weight 0, local pref 100, learned,
  no NO_ADVERTISE/NO_EXPORT, `containsAs path 4200000200`, `length ≥ d(k)`, and
  `length = d(k) → rendering matches the regex of shortest valley-free paths at k`
  (`reA0`, `reE0x`, `reC`, `reAp`, `reEp`). For `e0`: not generated, empty path.
- **Keep conditions** (`Keep.lean`, `link_classes`, z3): every link keeps routes within the
  receiver's interface (+ receivedFrom = sender's address; length 1 from `edge0_0`);
  `edge0_0` rejects everything (loop check). Main-RIB export of `edge0_0` handled with label `e0m`.
- **Invariant** (`Inv.lean`): `step_blockP` with `BlockRouterP` built from structural checks
  (native_decide on configuration/topology), the keep conditions, and edge0_0's redistribution
  (`Orig.lean`, `route_vc`).
- **CB-graph** (`CB.lean`, `Graph.lean`): index `Idx = base | conv`.
  `Qbase`: main RIB is a `mainRib`, offering distance-0 forwarding routes to each link's /31
  (next hops resolve), and at edge0_0 the connected destination route.
  `Qconv`: edge0_0 selects its own route (`OrigPost`); others select at least one route, which
  is in the main RIB, and every selected/main route for the destination is shortest (`DPre`).
  Roots: `(v, base)` for all v; `(e0, conv)` with own `[base]`. Edges: every link one hop
  further from edge0_0 (`isStep`), own `[base]`.
  Edge VC (`edge_vc`): candidates analysed with `bgpCandidates_fits` (candidates heard from the
  source over the edge's link are shortest), the delivered route is a candidate
  (`bgpCandidates_mem`, `exports_mem`), shortest routes dominate (`dominates_vc`, Dom.lean),
  `selectBgp_dominant_of`.
- **Delivery conditions**: `Deliv.lean` (z3: what is delivered, if anything, is shortest, next
  hop = sender, receivedFrom = sender) and `Sent.lean` (cvc5: something is delivered). Each
  solver times out on the other half. For `c`/`ap` the converged predicate adds a negative
  regex (no AS of the receiver tier outside pod 0 on the path), proved from the positive regex
  by `regular` (Dom.lean); it lets the solver dismiss the loop check.
- **Failures**: `eventuallyStable_chains` with k = 5; certificate from `findChains` (6 disjoint
  chains per edge router), checked by `native_decide` (`cert_ok`).
- **Valley-freeness** (`Valley.lean`, `Tokens.lean`): from length + regex, the solver shows no
  segment has brackets (so segments are single ASes) and reads the AS tokens; tiers of the
  tokens by native_decide on the topology (`tiers_ok`).

## native_decide uses (no routes of BGP links)
hostnames/indices, sizes, router structure (no OSPF/IS-IS/statics/aggregates, sessions,
multipath), configured base (connected) routes, redistribution policy name, `stepCheck`,
remote-address distinctness, tiers of AS numbers, chain certificate, edge kinds,
`"4200000200".toNat?`.
