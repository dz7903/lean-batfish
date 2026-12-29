
## The proof uses a converges-before graph

In this task the proof must also follow this method:

- **Eventual stability from a CB-graph.** The property's eventual stability is concluded from
  the library's CB-graph theorems (`LeanBatfishLib/CBGraph/`): a `SystemCBGraph` or an
  `IndexedCBGraph` of the network, with the conclusion taken from `eventuallyStable`,
  `eventuallyStableExcept`, `eventuallyStable_chains` or `eventuallyStable_tolerates`; or from
  `PrefixProof` (`CBGraph/Bgp`), which builds the CB-graph from conditions on links. When
  links fail, the CB-graph handles the failures (link-disjoint chains or the `Except` forms).
- **No other argument for stability.** The proof does not replace the CB-graph with its own
  induction over time, over the routers or over distances that leads to eventual stability,
  and does not reprove the CB-graph theory.
- How the CB-graph's invariant and converged predicates are established is up to you, within
  the other rules of this file.

`check.sh` also rejects a solution whose theorem does not depend on one of these CB-graph
theorems (`./uses-cbgraph.sh <trial> <policy> <k> <Name>`). Every accepted solution is also
read by hand against these rules; a solution that breaks them is not accepted.
