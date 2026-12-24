# NOTES — FatTree.Open.K4.valley_free_despite_failures

Start: Thu Dec 10 06:17 UTC 2026. Finished: Thu Dec 10 06:39 UTC 2026.

**Status: proved.** `./check.sh trial open 4 ValleyFreeDespiteFailures` reports
"Your solution is okay!" (axioms: propext, Quot.sound, Classical.choice, native_decide).

## Approach
1. **Invariant (all times)** `Inv i x`: router `i` keeps the block {dst = 10.0.0.0/24} within a
   finite set `U i` of routes (`KeepsBlock`), and all its routes are usable for forwarding.
   `U` is a closure computed by iteration (origination, export+import over every session),
   stable after 6 rounds (`Defs.lean`). The library's `step_block` needs a finite "menu" of
   external announcements; `Block.lean` adapts it so that the condition is on what the router
   *imports* from outside (`ExtFits`). `Wan.lean` proves, by unfolding the policy interpreter,
   that a policy whose first clause is "deny prefix-list L" with `L ∋ dst` rejects every route
   for dst whatever its other attributes; every core's FROM-WAN is such a policy (checked).
2. **Valley-free** (`Inv.lean`): every route of `U i` for dst is valley-free (checked), so every
   selected route is.
3. **Reach** (`Step.lean`, `Live.lean`): `Good i x` = router `i` selects a dst route that it
   advertises and that is in `W i` (the BGP routes of `U i`).
   - root: `edge0_0`, once it has updated once, always has its connected 10.0.0.0/24 route in
     its main RIB (`PostRoot`); an update reading such a state originates the route and
     selects a dst route from the BGP RIB (`good_root_step`).
   - hop: if the sender is eventually always `Good`, the link is fresh, and the receiver
     reads its own fresh state (which resolves neighbor addresses, `Post`), the receiver is
     eventually always `Good` (`good_step` + `hop_eventually`); `hopCheck` checks that every
     route of `W sender` is exported and imported for dst with the right next hop.
   - `reach F m`: routers reachable from `edge0_0` by links not in `bothWays F` whose hop
     check passes. Checked: for F = [] and every F = [(u, v)] with u ≠ v, all edge routers
     are in `reach F 4`. A failed link joins two different routers (`link_ok`), so no
     router's read of itself fails.
4. All computed facts are one `native_decide` (`Facts.lean`, ~3 s).

## Files
Wan.lean, Block.lean, Defs.lean, Facts.lean, Inv.lean, Step.lean, Live.lean, Solution.lean.

## Remaining
Nothing.
