verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier (marks by `contains`, the AS path by a regular language on its rendering) and 18
  facets (destination class by block and length, class regexes, services). No list of routes.
* Conditions: all links and imports, by four `link_classes` joined by `LinkTable.vc_of_parts`.
* `kindsTable` is a list of links and of the traffic they are closed to, found by running the transfer on sample routes; the
  rules allow any way of finding it, since the solver proves each claim. Upward links are claimed silent and proved so.
* `native_decide`: `netOk`, `reachOk`, `baseIn`, tiers, regex parsing.
