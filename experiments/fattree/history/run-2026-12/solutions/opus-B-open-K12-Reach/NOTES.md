# Notes: FatTree.Open.K12.reach

Started: Fri Dec 18 11:39 UTC 2026.

## Status
**Proved.** `./check.sh trial open 12 Reach` passes: the audit, comparator (kernel check,
axioms propext/Quot.sound/Classical.choice plus native_decide), and uses-cbgraph
(`SystemCBGraph.eventuallyStable`).
Fri Dec 18 12:10:34 UTC 2026: finished. Building the solution takes about 30 s, mostly the `native_decide`.

## Approach (SystemCBGraph, index type `Idx = nh | route`)
Everything is stated for any network `N` and table `Ut` that pass `allChecks N Ut`.
The fat tree passes it by one `native_decide` (`Graph.allChecks_ok`). Making the proof
generic avoids elaborating `network.routers[v]` on the concrete network, which hits
max recursion. Passing the table `Ut` as a parameter makes `native_decide` compute the fixpoint
only once.

- **Defs.lean.** `block` = {dst}. `Utab` is the computed fixpoint of the routes in the
  block each router may hold (5690 routes, at most 72 per router). `routerCheck` holds the
  per-router checks: `blockRouterCheck` with an empty menu, the WAN import shape, and the
  admin, statics and OSPF/IS-IS facts. `G` holds the BGP routes for dst. `linkOk` says every
  `G` route of the sender is exported and imported over the link, with the sender's address
  as next hop. `originCheck` covers edge0_0.
- **Lemmas.lean.** `process_reject_first` and `importRoute_reject_first`: a policy whose first
  statement is `if matchPrefixSet L then returnFalse` rejects L. FROM-WAN starts with
  INTERNAL, which contains 10.0.0.0/8, so no WAN announcement of dst is ever imported, whatever
  its attributes. Also: protocol of imported and redistributed routes, `localBest_cover`,
  and `exports_mem_inactive` (sessions advertise inactive routes).
- **Graph.lean.** CB-roots: `nh` at every router (no own predicates), and `route` at edge0_0
  (own `nh`). CB-edges: every link with `linkOk`, from `route` to `route` (own `nh`). Here
  the 864 down/up-valid links. Connectivity: `chainsOk` with k = 0 on certificates from
  `findChains`.
- **Proof.lean.** The verification conditions:
  - Inv = `KeepsBlock block (U v)`, kept by `step_block` with a menu built from the input
    itself; the external part of the check comes from the WAN rejection lemma.
  - Q nh: every BGP neighbor address resolves, and the connected dst route (edge0_0) is in
    main. It holds after any update, because the only admin-0 routes in main are base
    routes (BGP candidates have admin >= 1 by `bgpCandidates_admin`).
  - Q route: bgpBest has a route of `G`. `route_update`: a candidate for dst gives a
    selected one (`selectBgp_nonempty`), in `U` by Inv and a BGP route by protocol.
    Edges use `bgpCandidates_mem`; the edge0_0 root uses redistribution through `localBest`.
- **Assembly.lean.** `graph : SystemCBGraph`. The requirement follows from Inv (every
  dst route of `U` is FromOrigin, checked) and Q route of every router.
- **Solution.lean.** `reach := reach_of_checks allChecks_ok`.

## Remaining
Nothing.
