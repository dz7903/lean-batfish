# NOTES — FatTree.Open.K20.valley_free

date: Tue Dec 22 03:33 UTC 2026 (start)

## Result
**Proved.** `./check.sh trial open 20 ValleyFree` → "Your solution is okay!"
(date: Tue Dec 22 04:00 UTC 2026). Axioms: propext, Classical.choice, Quot.sound and the five
`native_decide` axioms of `Checks.lean`. No sorry and no axiom declarations.

## Files
- `Reject.lean`: a small analysis `rejStmt` showing that a chain of route-map clauses
  `if match prefix-list L then return false else ...` rejects a network (`rejStmt_spec`,
  `process_reject`, `importRoute_reject`). `step_filter`: a router's update is unchanged
  when input announcements whose import gives no route are removed.
- `Lemmas.lean`: `exports_mem'` (variant of `exports_mem` using `advertiseInactive` instead of
  activeness), `localBest_net` (localBest keeps a route of each network), the decision
  procedure `vfB` for `ValleyFree` with its soundness, `gather` (finite max of times).
- `Defs.lean`: `theU` (computed fixpoint: the dst routes each router may hold, 42202 routes,
  2..200 per router), `depthOf` (spanning tree from edge0_0, depth ≤ 4), `linkLive`, and the
  boolean checks `checkBasic`, `checkBlock`, `checkVF`, `checkLive`, `checkRoot`.
- `Checks.lean`: the five checks by `native_decide` (about 17 s).
- `Proof.lean`: the proof for any network passing the checks.
- `Solution.lean`: the theorem.

## Approach
- Safety (invariant, `inv_run`): every router keeps the block {dst} within `U i`
  (`KeepsBlock`, via `step_block` with empty menus) and holds only forwarding routes (`step_fwd`).
  WAN input: the cores' FROM-WAN denies INTERNAL first (contains 10.0.0.0/24), so every
  announcement for dst imports to nothing (`importRoute_reject`); the update equals the update on
  the input with dst announcements removed (`step_filter`), which satisfies `step_block`'s
  input hypothesis trivially.
- Valley-free: every dst route in `U i` passes `vfB` (`checkVF`), hence every selected dst route
  is valley-free.
- Liveness (`live_all`), by strong induction on depth: edge0_0 (root) eventually always selects
  its originated (non-routing) route (`sel_root`: after its first update its main RIB has the
  connected 10.0.0.0/24, which redistributes; `localBest_net`, `evictSameSource_source`,
  `selectBgp_nonempty`; and no import can give it a dst route, so its dst best paths are all
  non-routing). Every other router has a link from a router of smaller depth (`checkLive`)
  over which every possible dst best path of the parent is exported (advertise-inactive, no
  add-path) and imported with a next hop in a connected subnet (`sel_child`; resolution via
  `resolvable_mainRib`, using `Res`: after a router's first update its main RIB covers its
  connected subnets). Fairness gives: the router updates infinitely often, its reads of itself
  are eventually from after its first update, and its reads of the parent are eventually
  from after the parent stabilized (`ev_from`).
- Update never fails: `update_ok` with `stepCheck`; Open announcements have an IP next hop.

## What remains
Nothing.
