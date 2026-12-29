verdict: compliant

Read by hand (Claude, 2026-12-29).

* CB-graph: the conclusion is `PrefixProof.eventuallyStable`, the library's theorem, which builds a `SystemCBGraph`. The
  inductions in the solution are on fuel, lists, regular expressions and automaton states; none is over time, routers or
  distances. Reachability is the library's `Network.reaches`, computed.
* The interface `Pt` and the conditions on links are its own (group B may choose): an evaluator of route maps with
  oracles for the tests, and a decision procedure for regular expressions on rendered paths, both proved sound and run by
  `native_decide`.
* The three `elab`s in `QSort.lean` look up private names for `unfold` and `simp only`; they add nothing to the environment
  but the equation lemmas those tactics make.
