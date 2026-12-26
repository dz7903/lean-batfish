# Notes: FatTree.Tenants.K4.all_destinations

## Approach
- Updates never fail: the library's `stepCheck` is false for this network because the
  policy checker (`csmOk`) rejects community-set ACLs (`BLOCK-CORE3` on aggr1_1,
  `BLOCK-AGGR1_0` on core0), although their evaluation never fails. `NoFailureX.lean` /
  `StepOkX.lean` are copies of the library's `NoFailure`/`StepOk` with every name suffixed
  `X` and the `acl` case added to `csmOkX` (+ its soundness). `stepCheckX` holds (native_decide).
- Per destination d: computed closure `U d k` of routes router k can hold for d (block
  invariant `KeepsBlock`, via `step_block`), plus invariants `AllFwd` (step_fwd) and "best
  routes are non-routing or have admin >= 20" (bgpCandidates_admin).
- Liveness by a provider chain: origin edge redistributes its connected route; a router R
  gets a route once a neighbor K (provider) has one, if every route in U d K that can be a
  best path is exported by K to R, imported by R, with a resolvable next hop (checked by
  computation). Temporal lemma: if an update produces Q whenever its inputs satisfy
  eventually-stable predicates, then Q is eventually stable (fairness).

## Log
- Fri Dec 25 09:00:19 UTC 2026: started 08:52; exploration done, NoFailureX/StepOkX built, stepCheckX = true
- Fri Dec 25 09:09:25 UTC 2026: invariants (block, fwd, admin), E1, origin_update, provider_update proved (Proof.lean)
- Fri Dec 25 09:10:31 UTC 2026: DONE. Proof complete; `./check.sh trial tenants 4 AllDestinations` reports
  "Lean default kernel accepts the solution / Your solution is okay!".

## Files
- `NoFailureX.lean`, `StepOkX.lean`: renamed copies of the library's no-failure checker with the
  community-set ACL case (imports `LeanBatfishLib` first, so auto-generated aux lemmas are
  not regenerated, which would clash on import).
- `Temporal.lean`: `evAlways_update` (fairness argument) and helpers.
- `Routing.lean`: `localBest_network`, `bgpCandidates_orig`, `exports_mem_adv`, `mainRib_routing`.
- `Defs.lean`: closure `Utab d`, checks `globalB`, `destB d` (block check, provider chain
  `goodB` with fuel 5 for every edge router).
- `Proof.lean`: invariants, update lemmas, provider chain, `eventually_reach`, `destB_all`
  (native_decide over the 8 destinations).
- `Solution.lean`: the theorem.

## What remains
Nothing for k=4.
