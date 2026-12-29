# NOTES — FatTree.Paths.K4.external_route

## Status: PROVED
`./check.sh trial paths 4 ExternalRoute` passes (audit ok, comparator accepts, CB-graph found through
`ReachSpec.eventuallyStable → PrefixProof.eventuallyStable → SystemCBGraph.eventuallyStable`, axioms
include `Crush.crushSorry`). Build: ~2.5 min (Table.lean, `link_classes`).

## Approach
`ReachSpec` (Smt/Reach) with symbolic interfaces (`Spec.lean`), one per (tier, class t):
- all: BGP route, routing, 65003:1, no NO_EXPORT / NO_ADVERTISE, path in class t only (`Only`, the
  8 class regexes as literal `re%` constants);
- core: no 65000:1, path `64500 (AS<4200000000)*` (`Re.path`, `Re.lessThan`);
- aggr: 65000:1, path `coreAS (AS<4.2e9)*`; edge: 65000:1, path `aggrAS (coreAS|AS<4.2e9)*`.
Cases = classes 1..8. `delivers` = every down link but the closed ones (`closed`, found by sending a
sample route of each class down the tree with `#eval` in a scratch file; the solver checks the claim).
Up links are `silent` (below the cores every route for p carries 65000:1, which TO-CORE / TO-AGGR deny).
`M` (announcements): InOrder's facts + the prefix outside the 4 fabric blocks (literal prefixes).
`Table.lean`: one `link_classes` proves all conditions (links and WAN imports).
`Solution.lean`: `ReachSpec.eventuallyStable`; by hand: the setting gives `M` (`inRe_path`,
`inRe_lessThan`, `regexFind_of_parsesTo`), the interfaces give the requirement (`ofClass_iff`).
`native_decide` only for structure: netOk, reachOk, baseIn, which indices are cores/edges, the
fabric blocks as literals, regex parsing.

## Pitfall found
`link_classes`' `testsPrefix` only sees prefix tests that are direct children of a hypothesis
(`Expr.foldlM`), so `blk.containsPrefix n = false` hypotheses were not seen and the WAN-import branch
"prefix in FABRIC" was not sent to the solver in bits. Fix: `M` also states two (always true) bounds
on `r.network.len`, which `testsPrefix` counts; then `prefix_bits` + solver close it.

## Log
- 17:40 start.
- 17:52 main theorem compiles given `table_ok`; all link classes proved by the solver on first try;
  WAN imports fail on the prefix list.
- 18:05 found the `testsPrefix` issue; input table proved.
- 18:30 full build OK (forgot `Shape` in the unfolding list once: 19 min of failing solver runs).
- 18:33 `./check.sh trial paths 4 ExternalRoute` passes.
