# NOTES — FatTree.Exits.K20.external_route

start: Fri Dec 25 22:31 UTC 2026

## Approach

A `SystemCBGraph` of `network.system` (`Solution.lean`), conclusion from
`SystemCBGraph.eventuallyStable`.

- **Invariant** (`Graph.Inv`): `KeepsBlockP (· == p) (Ifc S v)` and `AllFwd` (routes usable for
  forwarding, `step_fwd`). The interface `Ifc S v r` is symbolic: `BaseI (downOf v) r` (not
  generated, routing, BGP attributes with `externalTag`, `downTag` exactly below the cores, no
  NO_EXPORT/NO_ADVERTISE), `ForTenants S r`, and AS-path atoms: at cores no AS of the
  aggregation/edge routers on the path (`NoAS aggrASes`, `NoAS edgeASes`), at aggregation
  routers no AS of the edge routers.
- **Converged predicates** (`Graph.Q`): `conn` (the BGP peers' addresses resolve in the main
  RIB) and `has` (a best BGP route for `p`, active in the main RIB).
- **CB-roots**: every router reaches `conn` in any update (`conn_step`); a core with `conn` reaches
  `has` from the WAN's announcement (`has_root`). **CB-edges**: every link down whose policies
  test no tenant of `S` (`edges S`): sender `has` + receiver `conn` ⇒ receiver `has`
  (`edge_vc`).
- **Link conditions by the solver** (`link_classes`, tables in `Defs.lean`, proofs in
  `Links*.lean`), S-free thanks to labels:
  - `up`: a down-tagged route is not sent up (aggr→core, edge→aggr);
  - `keep d t c` (16 labels, one table per tenant): down a link, the route stays external,
    gets `downTag`, keeps tenant `t`'s membership `c`;
  - `asKeep edgeASes`: core→aggr adds no edge AS to the path;
  - `deliver d K A`: a route without the tenants `K` (those the link's residual tests,
    computed by `tenK`) and without the receiver's AS `A` on its path is delivered with the
    sender's address as next hop.
  `Links.lean` turns the tables into `LinkVcs`.
- **WAN imports** (`Wan.lean`): the cores' `FROM-WAN` has 3 distinct residual programs; for each,
  a generic verification condition over any `ImportInfo` is proved by `crush` after
  `staged_unfold` (keep: interface; deliver: accepted when no internal mark, a tenant tag (some
  cores refuse announcements without one), prefix not in FABRIC, no fabric AS), and brought to
  each core by `import_sound` after `native_decide` checked which program the core has.
  `fab_of_external` proves `External p → FABRIC.permits p = false` (bit lemma on UInt32).
- **Computation** (`Facts.lean`, `Graph.lean`): structure facts by `native_decide` (indices,
  configurations = snapshot's, empty OSPF/IS-IS/statics, no multipath/add-path, connected routes
  resolve peers, WAN peers, `stepCheck`), and the chain certificates (`chains_ok`: for each of
  the 72 tenant lists of length 1–2, every edge router's `has` has a chain, `chainsOk` k = 0,
  certificates found by `Search.findChains`).

## Findings
- The theorem is true for this network: for every S, every edge router keeps a down path whose
  links are open to S (checked by `chains_ok`).
- Pitfalls met: literal vs named communities in solver goals (use literal `tc`, `downC`, ...;
  `NoExpI` keeps pre-export's named form); `route_vc` hangs on the WAN import (used residuals);
  `network`/`snapshot` must be `local irreducible` in proof modules (elaboration unfolds them).

## Status / log
- 23:22 design fixed; 23:40 Defs, Wan, Facts build.
- 00:18 all link tables proved (sequential builds: Deliver 351 s, As 902 s, Up 112 s,
  Keep1–8 ≈ 105 s each).
- 00:26 Graph and Solution compile.
- 00:31 `lake build experiments.fattree.runs.trial.Solution` succeeds (chains_ok ≈ 5 min).
- 00:39 `./check.sh trial exits 20 ExternalRoute` passes: audit ok, comparator ("Your solution is
  okay!"), CB-graph found (`SystemCBGraph.eventuallyStable`), axioms include `Crush.crushSorry`.

## What remains
Nothing for this theorem. Build note: build the `Links*` modules one at a time (in parallel
they overload the machine and the solver times out); a clean build of everything takes about
35 min.
