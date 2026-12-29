verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier and class (marks by `contains`, the AS path by a regular language on its rendering, the
  class regexes). No list of routes.
* Conditions: all links and imports, by one `link_classes`.
* `closed` is a list of links, found by running the policies on sample paths; the solver proves each claim.
* `native_decide`: `netOk`, `reachOk`, `baseIn`, the prefix list against blocks, regex parsing.

The container was stopped 63 s after the agent's final message; nothing was cut off.
