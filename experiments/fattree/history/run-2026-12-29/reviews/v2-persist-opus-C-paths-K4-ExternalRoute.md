verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier and class (marks by `contains`, the AS path by a regular language on its rendering, the
  class regexes). No list of routes.
* Conditions: all links and imports, by one `link_classes`.
* `closed` is a list of links, found by sending sample routes; the solver proves each claim.
* `native_decide`: `netOk`, `reachOk`, `baseIn`, tiers, the fabric's blocks, regex parsing.

The bounds on the prefix's length in `M`, which always hold, work around a bug of the library (fixed in 8e526bd2).
