# Notes: FatTree.Open.K4.valley_free

- Thu Dec 10 05:05 UTC 2026: started.
- 05:20: WAN rejection, input filtering, computed route sets and checks done.
- 05:23: **proof complete**; `./check.sh trial open 4 ValleyFree` passes (comparator accepts,
  the theorem depends on `SystemCBGraph.eventuallyStable`). Nothing remains.

## Approach

A `SystemCBGraph` of `network.system` with admissible inputs `Open network`
(`CB.lean`, `G`); the theorem is `G.eventuallyStable` with targets `(v, rt)` for every router.

- **Invariant** (`Inv.lean`): `KeepsBlock blk (U v)` (every route for dst in the main/BGP RIBs
  is among a computed finite set `U v`) and `AllFwd` (all routes forwarding). Preserved by
  `step_block`/`step_fwd` from the library. `U` (`Data.lean`) is the closure of edge0_0's
  connected route under redistribution and export/import on every session (fixpoint reached;
  2–8 routes per router), and every route in it is valley-free (checked by `native_decide`).
- **WAN** (`Wan.lean`, `Input.lean`): under `Open` the WAN may announce dst. The library's
  policy bound analysis cannot show a "deny prefix-list first" route map rejects, so
  `Wan.process_rejects` evaluates the interpreter symbolically for a policy whose first statement
  is `if <prefix list> then return false`: FROM-WAN rejects all of 10.0.0.0/8. Hence those
  announcements can be dropped from the input without changing the update
  (`update_filt`), and `step_block` applies with an empty menu.
- **Predicates** (`Graph.lean`): `conn` (session next hops resolve; root at every router, from
  connected subnets), `orig` (edge0_0 has its connected route in main; root), `rt` (router
  selects a route for dst, active in main; at edge0_0 a root with own `orig`, the selected
  route being a BGP route ≠ the connected one; elsewhere CB-edges over each link whose
  check `edgeB` passes, own `conn`).
- Connectivity of the targets and `edge_ne` checked by computation (`connected`).
- `Model.lean`: helper lemmas (export of self-originated best paths, `localBest` keeps every
  network, redistributed candidates, protocols of redistributed/imported routes).
