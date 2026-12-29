verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier (marks by `contains`, the AS path by a regular language on its rendering: ASes
  of the tiers above, then 64500, then outside ASes) and one facet per class regex and answer. No list of routes.
* Conditions: all links and imports, by four `link_classes` joined by `LinkTable.vc_of_parts`; one inclusion of AS
  number formats by `crush`. Upward links are claimed silent and proved so.
* `deliverList` is a list of links, found by running the transfer on sample paths; the rules allow any way of finding
  it, since the solver proves each claim.
* `native_decide`: `netOk`, `reachOk`, `baseIn`, tiers, regex parsing, prefix list against blocks.
