# NOTES — FatTree.Plain.K40.valley_free

start: Tue Dec 22 23:05:23 UTC 2026
done:  Tue Dec 22 23:33:35 UTC 2026  — `./check.sh trial plain 40 ValleyFree` prints "Your solution is okay!"

## Status
PROVED. No sorry, no axioms beyond propext/Quot.sound/Classical.choice and the
native_decide axiom of `FatTree.Plain.K40.check_ok`. (A negative check, `check network = false`
by native_decide, is rejected, so the check really is evaluated.)

## Approach
A generic proof for any network that passes a boolean check (`FatTree.VF.check`), then one
`native_decide` on the 40-pod network (Solution.lean).

- `Checks.lean`: the check. Origin `o` = edge0_0, hop distances `D` (relaxation), per-router
  facts (BGP only, no OSPF/IS-IS/statics/generated/aggregates/announcements, no multipath,
  base routes forwarding and not for dst except at o, distinct session remote IPs, a neighbor
  one hop closer, distance ≤ 4, tiers), per-session facts (eBGP, AS numbers, no import
  policy, export policy = `if common() then accept else reject` with common = `return true`,
  no communities sent, advertise-inactive, connected route covering the neighbor address,
  d(i) ≤ d(k)+1, local "up/down phase" condition on shortest steps), the origin's own routes
  (empty AS path, non-routing, ...), distinct AS numbers, and the library's `stepCheck`.
- `Transfer.lean`: export policy evaluated (simp + rfl); export/import of a route explicitly.
- `Graph.lean`: `Chain` (AS path follows sessions back to o); length ≥ distance; nodes of a
  shortest chain are closer; a shortest chain's tier list is up-then-down (phase induction).
- `Cands.lean`, `Step.lean`: one update. Invariant `Inv` (dst best paths are `GoodDst`:
  a chain, and at o one of its own routes; dst main routes are base or BGP) is preserved;
  `Updated` holds after any update; `Sel` (a dst best path exists and every dst best path
  has AS-path length = distance) follows at o, and at i ≠ o from `Sel` of closer routers
  (dominance via `selectBgp_dominant` / `prefCmp`).
- `Run.lean`: under a fair schedule, if R holds from some time on and updates reading R
  give Q, then Q holds from some time on.
- `Main.lean`: Inv always (run_invariant_adm), then Updated, then Sel by levels of distance
  0..4; then requirement: Sel gives a selected route, Inv+Sel give a shortest chain, hence
  valley-free (`pathTiers` computed from the chain).
