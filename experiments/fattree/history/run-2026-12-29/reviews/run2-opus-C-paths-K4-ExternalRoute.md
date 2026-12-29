verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `ReachSpec.eventuallyStable`, through `PrefixProof.eventuallyStable` to
  `SystemCBGraph.eventuallyStable`.
* Interfaces: one predicate per tier (marks by `contains`, three regexes on the rendered AS path, no fabric AS of the
  tiers below on the path) and one facet per class regex and answer. No list of routes.
* Conditions: all links and imports, by four `link_classes` joined by `LinkTable.vc_of_parts`; four facts about the
  WAN's path by `crush`.
* `native_decide`: `netOk`, `baseIn`, `reachOk`, tiers, regex parsing, prefix list against blocks.

Note: the agent ended at its time limit saying that the proof was not finished: it had not rebuilt after its last
edit (the fact `wellFormed`). The official check built everything from scratch and accepted it (15 minutes of
solving), so the last edit was what was missing.
