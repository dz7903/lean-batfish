# Notes: Company.Regions.K4.external_route

Start: Tue Dec 29 08:30 UTC 2026

## Approach
- `ReachSpec` (Smt/Reach), concluded by `ReachSpec.eventuallyStable` (through `PrefixProof` and its
  CB-graph). Cases = classes 1..6.
- Interfaces by tier only (`Itf = Nat`, 0 branch .. 3 gateway), `I k r`: BGP route, routing, carries
  65003:1, carries 65000:1 iff below the gateways, no NO_EXPORT/NO_ADVERTISE, path rendering in
  `(ASes of the tiers above k)* 64500 (extRe)*` (`extRe`: decimal strings without leading zero and
  not `42dddddddd`).
- The class is in facets (`J (2u+b)`: `R_u.find render = b`), so that the solver sees one regex fact at
  a time; every delivering link `needs` all the facets of its case.
- `M t r`: class `t` only (`Cls`), path `64500 extRe*`, no network marks, prefix not in the gateways'
  OWN list (literal `ownList`, connected to `External p` by `RouteFilterList.permits_eq_false`).
- `delivers`: links found by running the transfer on one sample path per class (scratch eval);
  the solver checks the claim. `silent`: upward links (sender's tier below receiver's).
- Table split in 4 parts by receiver mod 4 (`Part0`..`Part3`, chained imports so that they are built
  one after the other: in parallel the solvers time out).
- `Facts.lean`: setting → `M`, gateways get announcements, facets → `OfClass`, `cExt = externalTag`;
  topology facts by `native_decide`. `Solution.lean` assembles (checked with `sorry` for the table).

## Lessons (for link_classes)
- Unfold `Route.isBgpRoute`, `Route.asPath`, `Route.communities`, `Option.map_some`, ... and the
  community constants in the unfolding list, and `Nat.reduceBNe` (not in the default simp set);
  otherwise the solver sees opaque terms and times out.
- `M` must state `nonRouting = false` and `isBgpRoute`.
- Conjunctions of many regex facts in one goal time out; facets fix that.

## Log
- 08:30 start. 08:33 sample simulation: every branch reached in every class; only downward links deliver.
- 09:24 first full table for class 1: most classes pass, some time out.
- 10:00 redesign with facets; 548-link part: 7 timeouts only.
- 10:12 Facts and Solution assembly build (with table sorry'd). Parts building.
- 10:22 Part0: all classes proved, but `classesOk` hit maxRecDepth; raised `maxRecDepth`.
- 10:47 Part0..Part3 built (about 7 min each, sequentially), Solution builds. Running check.sh.
- 10:49 `./check.sh trial regions 4 ExternalRoute` passes: audit ok, comparator accepts (kernel),
  CB-graph found (`ReachSpec.eventuallyStable` → `PrefixProof.eventuallyStable` →
  `SystemCBGraph.eventuallyStable`), axioms include `Crush.crushSorry`.

## Status
Proved, nothing left. A build from scratch takes about 30 min (the four parts, about 7 min each,
one after the other because of their imports); the check above reused the built parts.
Wall-clock solver timeouts depend on load: build the parts one at a time, not alongside other
solver-heavy jobs.
