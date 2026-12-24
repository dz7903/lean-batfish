# Notes: FatTree.Plain.K20.valley_free

Start: Sat Dec 19 10:05 UTC 2026. **Status: proved** (`./check.sh trial plain 20 ValleyFree`
passes: comparator accepts, the theorem goes through `SystemCBGraph.eventuallyStable`, and its
axioms include `Crush.crushSorry`).

## Approach

The fabric under `plain` routes by shortest AS path. Every router has a *role* (`Defs.lean`):
`e00` (edge0_0, the origin), `a0` (aggr0_*), `e0` (edge0_x, x > 0), `core`, `aP` (aggregation
routers of pods > 0), `eP` (edge routers of pods > 0), with shortest-path lengths
d = 0, 1, 2, 2, 3, 4.

* **Interface** (`Iface`, used through `KeepsBlockP` with block = {dst}): for `e00`, an empty
  path rendering, received from itself, connected or non-routing; for the others, weight 0,
  local preference 100, protocol bgp, learned, not generated, routing, no NO_EXPORT /
  NO_ADVERTISE, the origin AS on the path (loop check `containsAs`, so that edge0_0 rejects
  what comes back), `d ≤ length`, and `length = d → the rendering matches the regex of the
  role's shortest paths` (e.g. `^4200(00[1-9]|01[0-9])10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$`).
* **Link conditions, by the solver** (`Vcs.lean`): `link_classes` on three tables of the 8000
  links (keep the interface: 10 classes; main-RIB export of edge0_0; deliver a shortest route
  along links to a role one step further: 5 classes, cvc5); `dominates_vc` (a shortest route
  beats the others); `route_vc` on edge0_0's redistribution policy (read from the snapshot by
  `config_eq_of_hostname` and `rfl`).
* **Invariant** (`Inv.lean`): `KeepsBlockP … ∧ AllFwd`, kept by `step_blockP` / `step_fwd`.
* **CB-graph** (`Graph.lean`, `SystemCBGraph`, index `Bool`): `Qconn v` (next hops of the
  sessions resolve; edge0_0's main RIB has its connected route) is a root at every router;
  `Qsel e00` is a root with own `Qconn`; `Qsel v` (a route for dst selected, every selected /
  main-RIB route for dst has length d, one is sent) comes over one edge from a neighbor one
  step closer (`Edge.lean`, `Roots.lean`). Connectivity: `closure … 6` by `native_decide`.
* **Valley-free** (`VF.lean`, `VfVcs.lean`): at an edge router a selected route has length d
  and matches the regex; the solver peels the rendering AS by AS and bounds each AS number;
  tiers of those ranges by `native_decide` on the topology.

Structural facts (sessions, connected routes, roles, tiers) are by `native_decide`
(`Facts.lean`); they mention no route a router holds.

Pitfall: elaboration must never unfold `network` (huge): `net` is an irreducible alias and
`roleOf`, `links`, `cfgOf` are irreducible; the final step rewrites `net` back to `network`.

## Milestones
- 10:20 keep-the-interface link conditions proved by `link_classes`.
- 10:35 deliver conditions (cvc5), dominance, edge0_0's redistribution.
- 10:56 invariant and the CB-edge condition.
- 11:00 roots, CB-graph, connectivity.
- 11:06 valley-free from the regex; Solution; `check.sh` passes.
