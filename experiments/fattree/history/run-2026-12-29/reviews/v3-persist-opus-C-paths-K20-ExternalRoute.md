verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier and class (marks by `contains`, the AS path by a regular language on its rendering, the
  class regexes). No list of routes.
* Conditions: all links and imports, by one `link_classes` (64,800 conditions, 1,888 classes).
* Which links deliver (`downLinks`) is computed in the solution by sending one sample route of each class down the tree, and
  `reachOk` evaluates it. The rules allow this expressly ("may be computed in any way: the solver checks the claim"); no
  interface depends on the samples.
* `native_decide` otherwise: `netOk`, `baseIn`, tiers, regex parsing.
