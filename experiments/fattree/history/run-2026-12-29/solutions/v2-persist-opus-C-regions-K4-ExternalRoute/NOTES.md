# Notes: Company.Regions.K4.external_route

Started Tue Dec 29 16:28 UTC 2026.

## Approach
- `ReachSpec` (Smt/Reach) with interfaces `Itf = (tier, class)` (`Spec.lean`).
  Interface: BGP route, carries 65003:1 (and 65000:1 below the gateways), no NO_EXPORT /
  NO_ADVERTISE, AS path = one AS per tier above (regexes on AS numbers: gateways 420010000d,
  hubs 420000d10d, dists 420000d20d), then 64500, then ASes < 4200000000 (`Re.lessThan`), and
  in class t and no other (the 6 regexes of classRegex, parsed with `re%`).
- Routes only go down: every downward link adds 65000:1, every upward link refuses it.
- `M t` (announcements): as InOrder says, plus `ownList.permits network = false` (the
  gateways' OWN prefix list, written out as a literal so that the staged simp removes the
  import's OWN branch by that hypothesis; with the four `containsPrefix` facts instead, the
  string procedure refuted the branch before the solver could use the prefix facts).
- `delivers t u v`: downward links not in `closed t`. `closed` was found by running the
  policies on sample paths of each class (scratch eval, not in the solution); the solver checks it.
- `Links.lean`: `link_classes table_ok` (1194 classes, about 9 minutes, 16 cores).
- `Solution.lean`: native_decide only on structure (netOk, reachOk with 3 hops, baseIn, OWN list
  lines within ownBlocks, regex parsing); setting -> M; interfaces -> requirement;
  `ReachSpec.eventuallyStable` (PrefixProof's CB-graph).

## Status
- 16:56: Solution.lean elaborated with table_ok assumed.
- 17:15: table_ok proved; Solution builds. Running check.sh.
- Tue Dec 29 17:25:44 UTC 2026: DONE. `./check.sh trial regions 4 ExternalRoute` passes: comparator accepts
  ("Your solution is okay!"), CB-graph found (ReachSpec.eventuallyStable ->
  PrefixProof.eventuallyStable -> SystemCBGraph.eventuallyStable), axioms include
  Crush.crushSorry. Nothing remains.
