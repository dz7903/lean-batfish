verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `PrefixProof.eventuallyStable`, through `SystemCBGraph.eventuallyStable`. No induction over time,
  routers or distances of its own; reachability is the library's `Network.reaches`, computed.
* What the proof supplies are the conditions of `PrefixProof` (roots, links that keep the interfaces, links that deliver), by an
  abstract evaluator of route maps proved sound, facts about the class regexes, and prefix lists by first octets. The rules leave
  the way to these open.
* Audit clean, no `sorry`, no axioms but the allowed ones and `native_decide`'s.
