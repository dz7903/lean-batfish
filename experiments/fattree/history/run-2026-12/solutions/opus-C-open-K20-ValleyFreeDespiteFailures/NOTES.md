# Notes: FatTree.Open.K20.valley_free_despite_failures

- start: Tue Dec 22 05:28:54 UTC 2026
- 06:39 the theorem is proved (`lake build experiments.fattree.runs.trial.Solution` succeeds);
  axioms: propext, Quot.sound, Classical.choice, Crush.crushSorry, native_decide axioms.

## Approach

Block = the destination 10.0.0.0/24. Routers by kind (hostname, `Defs.kindOfHost`):
0 `edge0_0` (origin), 1 other pod-0 edges, 2 other edges, 3 pod-0 aggregation routers,
4 other aggregation routers, 8 second aggregation router of the other pods, 5 cores,
7 cores 10..19 (linked to the drained `aggr0_1`).

* **Interfaces** (`Defs.Iface`): predicates on the route's attributes: rendering of the AS path
  by regexes over the AS tokens of the tiers (`^420000010[0-9] 4200000200$`, ...), AS-path
  length, communities `65000:1` (DOWN), NO_ADVERTISE/NO_EXPORT absent, BGP route.
  Invariant `Inv v x := KeepsBlockP block (Iface (kindOf v)) x`.
* **Invariant** (`Inv.lean`): `step_blockP` with `BlockRouterP` for every router:
  - every BGP link's transfer: `link_classes inv_links : invTable` (8010 links, 55 classes,
    solver); dead labels (A0->O, E->A, Ap->C, C->A0) must give nothing;
  - redistribution at `edge0_0`: `route_vc` on a literal copy of its policy (`polO`, equality
    with the snapshot's by `rfl`);
  - WAN imports: `Staged.import_none_of_rejects` (FROM-WAN rejects 10/8), `rejectsNet` checked
    by `native_decide`;
  - other conditions (no OSPF/IS-IS, statics, announcements...) by `native_decide`.
* **Valley-free** (`DecodeVc`, `Decode`, `VF`): the rendering is peeled one AS at a time
  (solver: `PeelOk`, split at the first space; token bounds by cvc5), tiers by `native_decide`
  over the bounded ranges; `vf_of_iface`.
* **CB-graph** (`Graph.lean`, `Solution.lean`), `SystemCBGraph network.system (Open network) Bool {}`:
  - Q false: next hops of all neighbors resolve (connected /31 routes in the main RIB), and at
    the origin its connected route for the destination is in the main RIB. CB-root at every router.
  - Q true: a best path for the destination (a BGP route). CB-root at `edge0_0` (own: Q false);
    CB-edges over each delivering link (O->A0, A0->C, A0->E0, C->Ap, Ap->Ep), own: Q false.
    Delivery conditions by the solver: `link_classes dev_links : devTable` (45 classes).
  - Failures: `eventuallyStable_chains` with k = 9; certificates from `findChains` (10 chains
    per edge router), checked by `chainsOk` with `native_decide`.

## Lessons
- Never elaborate `network.routers[i]` concretely (whnf of the network); state lemmas for a
  generic `N` with `hN : N = network`. `rfl` between `invTable.links` and its value recurses; use
  `simp only [invTable]`.
- Solver: z3 times out on `str.from_int` with several tokens; peel with string variables
  (`x.contains " " = false`) and bound single tokens with cvc5.

## Status
- 06:44 `./check.sh trial open 20 ValleyFreeDespiteFailures` passes (audit ok, comparator ok,
  CB-graph theorem `SystemCBGraph.eventuallyStable_chains` used, solver axiom present).
  Clean rebuild of the folder: ~3 min (solver timeouts raised to 120-200 s for robustness).
- Nothing remains to prove.

## For the hand review
- `native_decide` checks: hostnames/indices (`hosts_check`), per-router configuration checks
  (`routers_check`, `graphs_check`: no OSPF/IS-IS, statics/announcements/aggregates outside the
  destination, sessions without add-path and advertising inactive routes, the connected /31
  routes of the BGP neighbors and the origin's connected route among the router's configured
  base routes, `rejectsNet` of the WAN imports), `stepCheck`, kinds and tiers of the hostnames,
  `tierOfAs` over bounded ranges of AS numbers, a literal regex on a literal string, the chain
  certificates (`chainsOk`), and `link_classes`' coverage checks. None of them is about a route
  carried by BGP; the only routes they look at are the configured connected routes.
- Every condition about what a BGP link carries is proved by the solver through `link_classes`
  (`inv_links`, `dev_links`); the origin's redistribution by `route_vc`; the string facts
  of the valley-free decoding by `crush`.
