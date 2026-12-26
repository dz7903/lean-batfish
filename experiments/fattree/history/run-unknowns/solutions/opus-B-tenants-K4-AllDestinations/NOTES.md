# NOTES — FatTree.Tenants.K4.all_destinations

Start: Fri Dec 25 07:22:37 UTC 2026

## Status: proved
`./check.sh trial tenants 4 AllDestinations` passes (audit ok, comparator accepts, CB-graph found:
`all_destinations → FatTree.Trial.stable → SystemCBGraph.eventuallyStable`).

## Approach
One `SystemCBGraph` per destination `d = serverSubnet p x` (origin router `o = 12 + 2p + x`),
built generically in `Stable.lean` (`graph`, `stable`) from data and Boolean checks in `CB.lean`:
- Invariant: `KeepsBlock` (library `Blocks.lean`) for the block {d} with a per-router route list
  `U v` computed by a fixpoint (`iterU`) and checked by `Network.blockRouterCheck`; plus "no
  connected route among the BGP best paths" (`cands_not_connected`).
- `Q v 0`: main RIB is a `mainRib` and holds the router's connected routes (CB-root at every
  router, own = []).
- `Q v 1`: router selects a BGP route for d. CB-root at `o` (own [0]: it redistributes its
  connected route for d); CB-edge `j → i` (own [0]) when every non-connected route of `U j` for d
  is exported to i, imported by i and has a next hop resolved by a connected route of i
  (`edgeB`); sessions advertise inactive routes and have no add-path.
- Connectivity: `chainsOk` with k = 0 on certificates from `findChains`, for all edge routers.
- All checks (`checkB`) are decided by `native_decide` for the 8 destinations (`Solution.lean`).

## Note on the copied NoFailure/StepOk
The library's `Network.stepCheck` is false for this network: aggr1_1 and core0 refuse tenants
through a single community list, which Batfish models as `CommunitySetMatchExpr.acl`, and
`csmOk` rejects `.acl`. `NoFailure.lean` and `StepOk.lean` copy the library files, with all
names suffixed by `T` (and the tactic macro `good` renamed `goodT`, flagged by the audit for
reading by hand; it's the library's macro, unchanged), and add an `acl` case to `csmOkT` and
its proof (evaluating an ACL can't fail if its lines can't). `network.stepCheckT = true` gives
`update_okT`: updates never fail. The copies import `LeanBatfishLib` first so that auxiliary
match lemmas are not generated twice.

## Files
- `NoFailure.lean`, `StepOk.lean`: the copies described above.
- `Lemmas.lean`: main RIB membership for distance-0 routes, exports over advertise-inactive
  sessions, a candidate from a redistributed route, no connected candidates.
- `CB.lean`: computed data and checks. `Stable.lean`: verification conditions and `stable`.
- `Solution.lean`: the theorem.

## Log
- Fri Dec 25 07:3x UTC 2026: copies build; stepCheckT true; checkB true for all 8 destinations.
- Fri Dec 25 07:39:42 UTC 2026: Stable.lean and Solution.lean done; check.sh passes.
