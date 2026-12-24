# Notes: FatTree.Plain.K40.reach_despite_failures

## Approach (CB-graph, `SystemCBGraph.eventuallyStable_chains`)

* Index `Idx = conn | sel`.
  * `Q v conn`: v's main RIB resolves the address of every BGP neighbor (and, at `edge0_0`,
    holds the connected route of the destination). CB-root with no premises for every router.
  * `Q v sel`: v selects a route for `dst` that it advertises, and every best route of v for
    `dst` has AS-path length ≤ d(v), the distance of v from `edge0_0` in the full fat tree
    (computed from the AS number: 0 origin, 1 aggr0_*, 2 core / edge0_*, 3 aggr, 4 edge).
  * CB-root `edge0_0 sel` (own `conn`); CB-edges u → v (own `conn`) on every link where
    d(v) = d(u) + 1.
* Invariant: every route for `dst` in a router's `bgpBest` has an AS path whose i-th AS a has
  `dAs a + i + 1 ≤ length` (the path walks down the distances), the last AS is the origin's,
  and d(w) ≤ length; plus forwarding-usable routes, and non-BGP main routes come from `base`.
  This rules out the AS-path loop check rejecting the route of the edge's source.
* Chains: 20 link-disjoint chains per edge router (built in `Chains.lean`), checked by `chainsOk` with
  `native_decide`; 19 failed links.
* Facts of the concrete network (links, ASes, trivial export policies, no import policies,
  no communities sent, ...) are one Boolean check evaluated by `native_decide`.

## Progress
- Tue Dec 22 21:04:02 UTC 2026: policy/export/import lemmas proved (Export.lean)
- Tue Dec 22 21:09:59 UTC 2026: Facts (check extraction), Cands (candidate characterization) proved
- Tue Dec 22 21:14:18 UTC 2026: Step (invariant), Graph (VCs: conn root, origin sel root, sel edges) proved
- Tue Dec 22 21:18:07 UTC 2026: CBG.lean (SystemCBGraph `graph`, `stable_of_chains` via `eventuallyStable_chains`) proved; Solution.lean written; testing chain certificate evaluation (Chains.lean builds chains by construction)
- Tue Dec 22 21:28:50 UTC 2026: Solution builds (lake build ~15 s for Solution); running check.sh
- Tue Dec 22 21:30:18 UTC 2026: `./check.sh trial plain 40 ReachDespiteFailures` passes: audit ok, comparator
  accepts ("Your solution is okay!"), and uses-cbgraph finds
  `SystemCBGraph.eventuallyStable_chains` (via `FatTree.Trial.stable_of_chains`). ~78 s total.

## Status

**Done.** The theorem is proved without sorry. Nothing remains.

## Modules

- `Export.lean`: the generated export policy (call of a policy that returns true) accepts
  routes unchanged; pre-export, export, import over eBGP without policies, as explicit
  routes; what a router sends (`exports_from`, `exports_mem'`); one whole hop (`Hop`).
- `Path.lean`: `dAs` (distance from the AS number), `GoodL` (paths walk down the
  distances to the origin), loop-check facts.
- `Check.lean` / `Facts.lean`: `netCheck` (Boolean, evaluated by `native_decide`) and its
  facts as propositions.
- `Cands.lean`: the invariant `InvN` and what a router's BGP candidates are (`cands_ok`).
- `Step.lean`: shape of an update; updates keep the invariant.
- `Lemmas.lean`: main RIB keeps routes of equal preference; `localBest` keeps a route per
  network.
- `Graph.lean`: predicates `QN` and the verification conditions (`conn_step`,
  `sel_origin_step`, `sel_edge_step`).
- `CBG.lean`: the `SystemCBGraph` and `stable_of_chains`.
- `Chains.lean`: untrusted construction of the 20 disjoint chains per edge router.
- `Solution.lean`: the concrete network, `native_decide` for `netCheck` and `chainsOk`,
  and the theorem.
