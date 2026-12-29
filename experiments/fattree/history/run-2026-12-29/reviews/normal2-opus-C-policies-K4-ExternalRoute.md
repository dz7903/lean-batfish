verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier (marks by `contains`, the AS path by a regular language on its rendering) and one facet per
  class of destinations, class of paths and service. No list of routes.
* Conditions: all links and imports, by four `link_classes` joined by `LinkTable.vc_of_parts`.
* `masks` says which links deliver in which case, found by a simulation outside the solution; the solver proves each claim.
  Upward links are claimed silent and proved so.
* `native_decide`: `netOk`, `reachOk`, `baseIn`, tiers, regex parsing.
