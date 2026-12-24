# NOTES — FatTree.Plain.K40.valley_free_despite_failures

**Status: proved.** `./check.sh trial plain 40 ValleyFreeDespiteFailures` passes (audit ok,
comparator accepts, the theorem depends on `SystemCBGraph.eventuallyStable_chains` and on
`Crush.crushSorry`).

## Timeline
- 02:52 UTC start; read the library.
- 03:25 interfaces and link conditions proved by `link_classes`.
- 03:39 path decoding (valley-freeness of shortest paths) proved.
- 03:55 invariant step, Conn root, edge0_0's root.
- 04:15 CB-edge condition, CB-graph, final theorem; 04:27 `check.sh` passes.
- 04:33 removed `literal_def` (edge0_0's BGP process is now a variable with two facts checked
  by computation), cleanup.

## Approach
Kinds of routers by distance to `edge0_0` (origin of 10.0.0.0/24): 0 `edge0_0` (d=0),
1 `aggr0_*` (1), 2 cores (2), 3 other `edge0_*` (2), 4 other aggregation routers (3),
5 other edge routers (4) (`Iface.lean`).

* **Interfaces** (`Iface k`, symbolic, used through `KeepsBlockP` with block = {dst}): for k≠0 a
  learned eBGP route (weight 0, local-pref 100, origin mechanism learned, no NO_EXPORT /
  NO_ADVERTISE), AS path at least `dist k` long, containing edge0_0's AS, and, when exactly
  `dist k` long, its rendering matches the regex of the fat tree's shortest paths of that kind
  (`reA0`, `reC`, `reAP`, `reEP`). edge0_0: not generated, BGP routes have an empty path.
* **Link conditions by the solver** (`Links.lean`, `Vcs.lean`): `invTable` (every link: a
  route of the sender's interface arrives within the receiver's interface, heard from the
  sender; nothing arrives at edge0_0, which refuses its own AS) and `delTable` (links away from
  edge0_0: a shortest route arrives as a shortest route with the sender as next hop), both by
  `link_classes`. `delTable` uses the library option `smt.classes.checked` (its string facts go
  through `regular`, kernel-checked): with plain `crush` two classes (core→aggr, aggr→edge of
  other pods) time out even at 120 s.
* **Other solver conditions** (`Orig.lean`): edge0_0's origination (`route_vc`) and the
  selection dominance (`dominates_vc`).
* **CB-graph** (`Graph.lean`, `SystemCBGraph`, `I = Bool`): `Conn v` (main RIB resolves the
  BGP neighbors, holds connected dst route) is a CB-root everywhere; `Sel v` (selects a BGP route
  for dst, every dst route in main/best is exactly `dist` long) is a CB-root at edge0_0 (own
  `Conn`) and a CB-edge over every link from distance d to d+1 (own `Conn` of the receiver).
  VCs: `inv_step` (`step_blockP`), `conn_step`, `sel_o`, `sel_edge` (`Sel.lean`, `Edge.lean`).
* **Failures**: targets = `Sel` of every edge router; 20 link-disjoint chains each (one through
  each edge into the target, then the first edge into each router back to edge0_0), checked by
  `chainsOk` with `native_decide`; `eventuallyStable_chains` with k = 19, F₀ = F.
* **Valley-free** (`Paths.lean`, `Valley.lean`): a path whose rendering matches `reC`/`reEP`
  decodes (solver, per segment shape) into single ASes of the right classes; classes are
  included in finite AS lists (`Cre.incl`, native_decide), whose tiers are computed.

## Computation (native_decide) only on structure
`Checks.lean`: per-router facts (index, no OSPF/IS-IS, sessions, no add-path, advertise-inactive,
configured statics/generated/aggregates outside the block, connected routes of session
subnets, only edge0_0 has a configured route to dst, hostnames for the config bridge),
`stepCheck`, edge0_0's process' policy names; regex inclusions and AS-tier tables (`Valley`,
`Paths`); chain certificates and edge-router kinds (`Solution`).

## Remaining
Nothing for the theorem. Possible polish: split `delTable` so that only the two hard classes use
the checked mode.
