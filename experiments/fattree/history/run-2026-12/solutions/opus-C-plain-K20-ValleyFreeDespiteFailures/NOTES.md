# NOTES — FatTree.Plain.K20.valley_free_despite_failures

start: Mon Dec 21 16:01:25 UTC 2026
done:  Mon Dec 21 16:58:53 UTC 2026  — `./check.sh trial plain 20 ValleyFreeDespiteFailures` passes
(audit ok, comparator ok, uses `SystemCBGraph.eventuallyStable_chains`, axioms include
`Crush.crushSorry`).

## Status
**Proved**, no sorry. Build: `lake build experiments.fattree.runs.trial.Solution` (~1 min from
scratch for the trial modules; the cvc5 classes take ~15 s each).

## Approach
A `SystemCBGraph` of `network.system` (`Graph.lean`), concluded with
`eventuallyStable_chains` (k = 9) and chain certificates found by `findChains` and checked by
`chainsOk` under `native_decide`.

* **Roles** (`Defs.lean`): e00 = edge0_0, a0 = aggr0_*, e0 = other edges of pod 0, c = cores,
  a = other aggregation routers, e = other edges; distance d = 0,1,2,2,3,4.
* **Interfaces** (symbolic, `Iface`/`IfaceB`): a learned eBGP route with weight 0, local
  pref 100, origin mechanism learned, no NO_ADVERTISE/NO_EXPORT, `containsAs path 4200000200`,
  AS-path length ≥ d and, when = d, the rendering matches the shortest-path regex of the role.
  edge0_0 holds only its connected route and its own route (empty path); it rejects every
  learned route (the path has its AS) — proved by the solver.
* **Invariant** (`Inv.lean`): `KeepsBlockP (· == dst) Iface ∧ AllFwd`, kept by `step_blockP`
  from the link conditions.
* **Solver VCs** (`link_classes`): `keep_vc` (every link keeps the interfaces, 8000 links in 10
  classes), `short_vc` (up links deliver a route one AS longer, heard from the sender, no error),
  `main_vc` (edge0_0's connected route exported directly); `route_vc` for edge0_0's
  redistribution (`Orig.lean`); `dominates_vc` for "shortest wins" (`Dom.lean`).
* **Converged predicates** (`Roots.lean`): `Qconn` (neighbors' addresses resolve; root),
  `Qorig` (edge0_0's connected route in main; root), `Qbest` (edge0_0: own route selected;
  others: an active shortest best path and every dst route in main/best paths is shortest).
* **CB-edges** (`Edge.lean`): `Qbest u → Qbest v` over each up link (e00→a0, a0→c, a0→e0,
  c→a, a→e), own `Qconn v`. Candidates from u are shortest (receivedFrom = u's address,
  sessions' remote IPs distinct per router), they dominate the others (solver), so v selects a
  shortest route, which is active in its main RIB.
* **Chains**: each edge router outside pod 0 gets 10 link-disjoint chains (one per aggr0_j);
  edge0_x likewise; edge0_0's target is a root.
* **Requirement** (`Parse.lean`, `Solution.lean`): selected routes at edge routers are shortest
  and match the regex; the AS path is a list of single ASes (else a bracket in the rendering, which
  the solver refutes), the solver (cvc5) and `regular` read each AS's numeric range from the
  regex, and `native_decide` computes the tiers of those ranges (topology only).

## native_decide uses
Topology/config only: router indices, hostnames vs snapshot (Bridge), processes absent,
sessions (no add-path, remote IPs distinct, no self-session), connected subnets of each session in
`base`, edge0_0's base has a connected dst route (configured connected routes), multipath off,
edge0_0's BGP process ids/policy names, roles, tiers of AS ranges, stepCheck, fwdRouterB, chain
certificates, link-class coverage (inside `link_classes`).

## Lessons
Never elaborate `network.routers[i]` with a `Fin` index or let Lean whnf `network`: lemmas
are stated for an abstract `N` with `hN : N = network` (rewrite with `rw [hN]`, never
`subst`); `roleOf`, `allLinks`, `roots`, `edges`, `targets` are `@[irreducible]`.

## Log
- 16:15 Defs + link tables proved by link_classes.
- 16:24 Parse.lean done.
- 16:36 Orig, LinksMain, Facts.
- 16:44 Inv.lean (invariant) done.
- 16:55 Roots, Best, Edge done.
- 16:57 Graph + Solution build; check.sh passes.
