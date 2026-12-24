# RF, plain, 20 pods — notes

Start: Sat Dec 19 08:51 UTC 2026. **Status: proved; `./check.sh trial plain 20
ReachDespiteFailures` passes (audit ok, kernel accepts, CB-graph and solver found).**

## Approach

CB-graph (`SystemCBGraph`, conclusion by `eventuallyStable_chains` with k = 9) with two
predicates per router (`Idx`): `.base` and `.sel`.

* Distance `d(v)` from `edge0_0` (hops, by hostname, `Iface.lean`): edge0_0 0, aggr0_* 1,
  core* and edge0_x 2, aggr_p_* (p ≠ 0) 3, edge_p_* (p ≠ 0) 4.
* Invariant: `KeepsBlockP block (Iface (d v))`, block = the destination prefix.
  `Iface d` (d ≥ 1, `IfaceD`): BGP attrs, weight 0, local pref 100, protocol bgp, learned,
  not generated, routing, no NO_ADVERTISE/NO_EXPORT, `d ≤ len`, `containsAs path 4200000200`,
  and `len = d → rendering ∈ R_d` (regex of the shortest paths, layer by layer).
  `Iface 0` (edge0_0): no BGP attrs, or originated (`Orig`: received from self, empty path).
* `QBase v`: main RIB resolves every BGP neighbor's address (+ at edge0_0 holds the
  connected route of the destination). Free CB-root of every router (`base_root`).
* `QSel v`: at edge0_0 it selects an `Orig` route (CB-root with own `[.base]`,
  `sel_root_o`); elsewhere an active best path for dst and all main/best dst routes are
  `SelD d` (= shortest). CB-edge along each link with d(v) = d(u)+1, own `[.base]`
  (`sel_edge`: delivery from the sender's selected route + dominance `dominates_vc`).
* Chains: `findChains` (untrusted) + `chainsOk` by native_decide for the 200 edge routers.

## Where the solver is used

* `Links.lean`: `link_classes linkVcs : table` — 12020 link conditions, 16 classes
  (kind 0: keeps the interface + receivedFrom; kind 1: keeps `SelD` along shortest links;
  kinds 3/4: the same for edge0_0's main-RIB routes via `transferMain`).
* `LinksDel.lean`: `link_classes delVcs : tableDel` (checked mode: `regular` for the AS-path
  facts, the rest by `crush`) — 4000 delivery conditions, 5 classes.
* `Step.lean`: `route_vc` for edge0_0's redistribution (`vcOrig`, `vcOrigSome`).
* `Edge.lean`: `dominates_vc` for `Dominates (IfaceD d) (SelD d)`.

## native_decide

Only structure: `Facts.lean` (`allRoutersOk`: indices, empty processes/peers/statics,
config flags, the routers' own base (interface) routes, hostnames/uniqueness, link
facts), `step_check`, `snap_size`, `bgp_o'`/`p0_policies`/`find_o` (edge0_0's BGP process
and redistribution policy name), `o_lt`, and `certOk` (chain certificates). Judgment call:
the base-route facts mention the routers' connected/local routes, which are configuration
literals (interfaces), not routes propagated by BGP.

## Files

`Iface.lean` (distances, regexes, interfaces, link tables), `Links.lean`, `LinksDel.lean`,
`Facts.lean`, `Step.lean` (facts, config bridge, step decomposition, per-link VCs,
origination VCs), `Inv.lean` (`inv_update`), `Roots.lean`, `Edge.lean`, `Solution.lean`.

## Timeline

- 09:30 — both link tables proved by `link_classes`. Lessons: label literals need
  `Nat.reduceEqDiff` etc. in the unfolding list; "ends with 4200000200" as the atom
  `containsAs path 4200000200` (rejection at edge0_0); exclude NO_ADVERTISE/NO_EXPORT;
  delivery needed checked mode (`regular`) — plain crush timed out on the
  "path contains the receiver's AS" refutation.
- 09:44 — `Facts`, `Step`, `Inv` (`inv_update`) proved.
- 09:47 — CB-roots (`Roots.lean`) proved.
- 09:53 — CB-edges (`Edge.lean`) proved.
- 09:55 — `Solution.lean` builds; `check.sh` passes.
