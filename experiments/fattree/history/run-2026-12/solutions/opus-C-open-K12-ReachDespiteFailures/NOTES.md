# NOTES — FatTree.Open.K12.reach_despite_failures

date: Fri Dec 18 12:58 UTC 2026 — start; reading library (CBGraph, Smt).
date: Fri Dec 18 13:12 UTC 2026 — invariant link table proved by the solver (24 classes).
date: Fri Dec 18 13:24 UTC 2026 — delivery table proved (`DelivLinks.lean`).
date: Fri Dec 18 13:32 UTC 2026 — invariant and its preservation by an update (`Inv.lean`).
date: Fri Dec 18 13:36 UTC 2026 — **complete**: `./check.sh trial open 12 ReachDespiteFailures`
  accepts (CB-graph via `SystemCBGraph.eventuallyStable_chains`; axioms include
  `Crush.crushSorry`; no `sorry`).

## Status

Proved, no sorry. Axioms: propext, Classical.choice, Quot.sound, Crush.crushSorry and the
`native_decide` auxiliary axioms.

## Approach

- **Block**: the prefix `dst` (10.0.0.0/24). **Roles** by hostname (`Iface.lean`): `e00`
  (edge0_0), `e0` (other edges of pod 0), `a0` (aggrs of pod 0), `c` (cores), `a` (other aggrs),
  `e` (other edges).
- **Symbolic interfaces** (`BgpIface`, `Iface`): on the AS-path rendering through regex
  constants (`reOrigin` = FromOrigin's regex, `reA0`, `reC`, `reA`), membership of community
  `65000:1` (DOWN), no-advertise/no-export, `generated = false`, and for edge0_0 `admin = 20`
  (its BGP route) or its connected route (`MainIface`). `aggr0_1` prepends its AS 3 times, the
  regexes allow it.
- **Invariant** (`Inv.lean`): `KeepsBlockP block (Iface role)` ∧ best paths in the block fit
  `BgpIface` ∧ `AllFwd`. Preservation: `step_blockP` + `bgpCandidates_fits` + `step_fwd`.
  - link conditions: `invTable` (all 1728 BGP links + 6 main-RIB links of edge0_0) by
    `link_classes` (`InvLinks.lean`, 24 classes, solver);
  - edge0_0's redistribution: `route_vc` on its literal configuration (`Orig.lean`; bridge by
    `config_eq_of_hostname`); other routers only hold BGP routes, so `redistribute_bgp`;
  - WAN imports: `Staged.rejectsNet` (configuration-only check, library lemma
    `import_none_of_rejects`).
- **CB-graph** (`Graph.lean`, `Solution.lean`): predicates `res` (BGP neighbors' addresses
  resolve in the main RIB; root everywhere, from the connected routes and `AllFwd`), `orig`
  (edge0_0's connected route for dst in main; root, by admin distance 0 vs 20), `best` (a best
  path for dst; root at edge0_0 from `orig` via redistribution, and CB-edges along
  e00→a0, a0→c, c→a, a→e, a0→e0 with `res` at the receiver). Delivery of each CB-edge:
  `delivTable` by `link_classes` (`DelivLinks.lean`, solver), then `exports_mem_adv`
  (sessions advertise inactive routes), `bgpCandidates_mem`, `selectBgp_nonempty`.
- **Failures**: `eventuallyStable_chains` with k = 5; chains found by `findChains` (6 per edge
  router: one per aggregation router index) and checked by `native_decide` (`certs_ok`).
- Requirement: `best` at every edge router; FromOrigin from `BgpIface` (regex `reOrigin` in
  every non-edge0_0 interface; empty path at edge0_0).

## Judgment calls (for the hand review)

- `native_decide` checks in `Facts.lean` mention the routers' *base* routes (connected/local
  routes built from the interface configuration): that those in the block are edge0_0's
  connected route, and that each BGP neighbor's address is covered by a connected route. These
  are configuration/topology facts, not routes carried by BGP links; every BGP-link condition
  goes through the solver.
- `attribute [local irreducible] FatTree.Open.K12.network` is used so that elaboration does not
  unfold the network (it changes no checking option).
