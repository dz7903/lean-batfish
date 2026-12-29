# NOTES — K4 external_route

## Approach
`ReachSpec` (`LeanBatfishLib/Smt/Reach`) → `PrefixProof` → CB-graph, conclusion by
`ReachSpec.eventuallyStable`.

- `Data.lean`: tiers of the routers, and for each down link a bitmask of the 48 cases `(d,t,s)` in which
  it is claimed to deliver. Computed outside the solution by a concrete simulation (two sample
  announcements per case, `/tmp` scratch file, not part of the solution). These are only claims; the
  solver checks them.
- `Iface.lean`: interfaces by tier `I k` (BGP route, externalTag, downTag below the gateways, no
  NO_EXPORT/NO_ADVERTISE, AS-path rendering in `pathRe k`: router ASes of the tiers above, `64500`,
  then ASes < 4200000000), facets `J` (dest class 1–4, path class 11–14, service 21–23), `M` for WAN
  announcements, `needs` = fewest facets a link's delivery depends on, up links `silent`.
- `Table<j>.lean`: `link_classes` on the part of the table of receivers `i % 4 = j`.
- `Solution.lean`: glue: `vc_of_parts`, `netOk`/`reachOk`/`baseIn` by `native_decide`, setting ⇒ `M`,
  interfaces ⇒ requirement (regex constants vs `classRegex` by `parsesTo` + `native_decide`).

## Log
- Tue Dec 29 22:01 UTC 2026: start.
- 22:08: concrete simulation: in all 48 cases every router gets a route; all 98 up links are silent.
  A trial `link_classes` on the links into gw0 and hub0_0 (113 classes) succeeded in 36 s.
- 22:12: glue of `Solution.lean` checks with `table_ok` assumed. Full tables building.
- 22:35: all four tables proved by `link_classes` (2227 classes, ~10–12 min per module when the four
  build in parallel; each needs `maxRecDepth` raised). Building `Solution` and running `check.sh`.
- 22:49: `lake build experiments.fattree.runs.trial.Solution` succeeds (~13 min from scratch for the tables).
- 22:53: `./check.sh trial policies 4 ExternalRoute` passes: audit ok, comparator accepts (axioms
  propext, Quot.sound, Classical.choice, Crush.crushSorry, native_decide), CB-graph found
  (`ReachSpec.eventuallyStable` → `PrefixProof.eventuallyStable` → `SystemCBGraph.eventuallyStable`),
  solver used.

## Status
Proved in full. Nothing remains.

`native_decide` is used only on facts that mention no route: `netOk`, `reachOk` (connectivity of the
delivering links claimed in `Data.lean`), `baseIn`, the tiers vs hostnames, and `parsesTo` (parsing the
class regexes). All link and import conditions (keeping, delivering, silent up links, facets) are
proved by `link_classes`.
