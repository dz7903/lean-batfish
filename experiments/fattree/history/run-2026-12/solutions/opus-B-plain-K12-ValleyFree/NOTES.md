# NOTES: FatTree.Plain.K12.valley_free

## Status: proved
`./check.sh trial plain 12 ValleyFree` passes: audit ok, comparator accepts, and
`uses-cbgraph.sh` finds `SystemCBGraph.eventuallyStable`.

## Approach (a converges-before graph)
`Trial.G : SystemCBGraph network.system (Quiet network) Idx {}` (Solution.lean), with the
conclusion taken from `SystemCBGraph.eventuallyStable`. There is no induction over time or
distance of my own. Connectivity of the targets is checked by computing `closure roots edges 6`
(`connected_of_mem_closure`).

- `dist v`: AS hops from `edge0_0`, read from the target tier list `T v` given by the hostname
  (Defs.lean). The per-link checks (`linkOkB`) make sure the numbers fit the topology.
- Invariant `Inv v`: dst routes in the main RIB are base routes or BGP routes. Dst routes in
  bgp/bgpBest are BGP routes and `goodB`: AS-path length ≥ dist v, and a route of length
  exactly dist v has `pathTiers = T v` and goes only through ASes of routers closer than v.
- `Q v conn`: the main RIB resolves every BGP neighbour address and holds v's own dst base
  routes. This is a root of every router (connected routes have distance 0 and metric 0).
- `Q v best`: bgpBest holds a dst route of length dist v (with empty communities), and every
  dst best route has length dist v. Root at `edge0_0` (own `conn`): the route it originates
  has weight 32768 and beats every learned one. An edge goes over every link u→v with
  dist v = dist u + 1 (own `conn`): the route from u has length dist v, and every other
  candidate is at least as long. Shorter paths win on `prefCmp`.
- Requirement: from `Q best` and `Inv`, an edge router's selected routes have tiers `T v`,
  which is one of [0], [0,1,0], [0,1,2,1,0], all valley-free.

## Files
- Transfer.lean: export/import over a plain session (the accept-all export policy evaluated
  symbolically; the sender's AS is prepended; the result is `Learned`).
- Defs.lean / Checks.lean / Facts.lean: definitions, Bool checks (`allOkB`, `N.stepCheck`) by
  `native_decide`, and their unpacking.
- Good.lean: `goodB` carries over one link (`good_step`).
- Helpers.lean / Step.lean: the shape of one update, where the candidates come from
  (`cands_ok`), `localBest` coverage.
- VCs.lean: inv_update, conn_update, root_update, edge_update.
- Solution.lean: the CB-graph and the theorem.

## Log
- 2026-12-18 00:48 start
- 01:05 Transfer lemmas proved; checks pass by native_decide.
- 01:09 all VCs proved.
- 01:11 Solution builds; check.sh passes.
