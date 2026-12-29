# Notes: Company.Policies.K4.external_route

date: Tue Dec 29 14:39:59 UTC 2026 — start.

## Approach
`ReachSpec` (Smt/Reach) with interfaces by tier, facets for destination class / AS-path class / service,
`delivers` table (literal) for the links open to each case, `link_classes` for all link conditions,
conclusion by `ReachSpec.eventuallyStable` (through `PrefixProof`, a CB-graph).

## Files
- `Spec.lean`: interfaces `Itf` by tier (AS path shape by `Re`, externalTag, downTag below the gateways, no
  NO_EXPORT/NO_ADVERTISE), facets (`Facet`: dest class d = 1..4, class t = 11..14, not class t = 21..24,
  service s = 31..33, not service = 41..43), `kindsTable` (kinds each down link is closed to, inferred offline
  from sample transfers; the solver checks the claims), `deliversF`, `needsF`, `spec`, `table`.
- `Links.lean`: `link_classes table_ok` (the solver).
- `Facts.lean`: facets from the setting / to the requirement (no solver; regex parsing by native_decide).
- `Solution.lean`: glue through `ReachSpec.eventuallyStable`.

date: Tue Dec 29 15:15 UTC 2026 — Spec/Facts/Solution compile against a stub of `table_ok`
(net_ok, reach_ok by native_decide pass). Link 28→32 alone: 19 classes proved in 9 s.
Remaining: the full `link_classes` (≈2400 classes); a 4-router part did not finish in 10 min.

date: Tue Dec 29 15:29 UTC 2026 — parts tested (one br, hub, dist, gw receiver): all classes proved, no
counterexample. Imports at gw1/gw2 (`match as-path KNOWN`) cost ~60 s of solver each (48 cases).
Full `lake build experiments.fattree.runs.trial.Links` started (estimated 45-75 min).

date: Tue Dec 29 15:47 UTC 2026 — the single `link_classes` ran 18 min and proved the classes, but failed at
the end with `maximum recursion depth` (assembling the classes). Now split into `Links0..3` (receiver % 4)
with `maxRecDepth` raised, joined by `LinkTable.vc_of_parts` in `Links.lean`. Rebuilding.

date: Tue Dec 29 16:02 UTC 2026 — Links0..3 built (≈13 min, in parallel), `Links.lean` joins them;
`lake build experiments.fattree.runs.trial.Solution` succeeds. Running `./check.sh trial policies 4 ExternalRoute`.

date: Tue Dec 29 16:03 UTC 2026 — **DONE.** `./check.sh trial policies 4 ExternalRoute`: audit ok, comparator
"Your solution is okay!", CB-graph found (ReachSpec.eventuallyStable → PrefixProof.eventuallyStable →
SystemCBGraph.eventuallyStable), axioms include Crush.crushSorry.

## Summary of the proof
- Interfaces (`Itf`, by tier): BGP route, AS path rendering in a `Re` language that lists the ASes of the
  routers above (one per tier) then `64500` and ASes below 4200000000; externalTag; downTag iff below the
  gateways; no NO_EXPORT/NO_ADVERTISE.
- Facets per case (d, t, s): dest class d, in class t and not in the other classes (parsed regexes
  `classRe1..4`), service s and not the others. Every down link keeps each facet (solver).
- Up links are `silent` (the sender's export drops routes with downTag; checked by the solver).
- `delivers` from `kindsTable` (which kinds each down link is closed to: computed offline by running
  transfers on sample routes, then checked by the solver); `needs` names the negative facets
  (or the dest class) that keep a route off the closed kinds.
- `reachOk` (native_decide): in every one of the 48 cases each branch router is reached from the gateways
  within 3 delivering links.
- Setting → `AnnIn` and facets → `Requirement` are proved in `Facts.lean`/`Solution.lean` by hand.
- Build cost: Links0..3 ≈ 13 min in parallel (most of it the gateways' imports with `match as-path KNOWN`).
