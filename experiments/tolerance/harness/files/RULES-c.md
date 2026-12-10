
## Symbolic proofs, verification conditions by the SMT solver

In this task the proof must also follow this method:

- **Symbolic interfaces.** The routes each router may hold for the destination are given by a
  predicate on a route's attributes (prefix, AS path through its rendering and regular
  expressions, communities, local preference, ...), and the invariant is `KeepsBlockP` with
  these predicates. An interface is not a list of routes, nor membership in a list or set of
  routes computed from the network.
- **Symbolic converged predicates.** The CB-graph's predicates are stated on routes' attributes
  and the routers' tables, not on computed lists of routes.
- **Verification conditions by the solver.** Every condition about the routes a BGP link
  carries (the transfer keeps routes within the receiver's interface; it delivers a route
  where the CB-graph needs one; it lets none through where the upper bound needs that) is
  proved by the SMT solver, with `link_classes`, `link_vc`, `route_vc` or `crush` as the
  library provides them.
- **Computation only on structure.** `decide` and `native_decide` check only facts that
  mention no route: the topology, configuration literals, the CB-graph's connectivity,
  chain certificates and cuts, regular-expression parsing.

`check.sh` also rejects the finite-list invariant and its checks (`KeepsBlock`, `step_block`,
`blockRouterCheck`, `keepsBlock_iff`, `keepsBlock_always`, `BlockSets`,
`BlockRouterP.of_check`), and a solution in which the axioms of `tolerates` do not include
`Crush.crushSorry` (`./uses-solver.sh <trial> <assignment> <k>`). Every accepted solution is also read
by hand against these rules; a solution that breaks them is not accepted.
