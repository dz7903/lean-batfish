# Notes: FatTree.Tenants.K20.all_destinations

date: Fri Dec 25 09:11:36 UTC 2026 (start)

## Status: PROVED
date: Fri Dec 25 09:38:07 UTC 2026 — `./check.sh trial tenants 20 AllDestinations` passes
("Your solution is okay!"), audit ok. No sorry, no axioms beyond the allowed ones and the
native_decide auxiliary axioms.

## Approach
For each destination d (the server subnet of one edge router):

1. **Invariant** (`Main.lean`, `Inv`): every router's routes for d (main RIB, BGP RIB, best paths)
   are among a finite list U_k (library `KeepsBlock`/`step_block`, checked by `blockRouterCheck`),
   and its routing best paths have admin distance ≥ 1 (`bgpCandidates_admin`). That rules out the
   origin's connected route as a "best path" when checking links.
2. **Base routes** (`G0`): after its first update, a router's main RIB is `mainRib (base ++ _)`, so
   its connected /31s (distance 0, metric 0) are always present and eBGP next hops resolve.
3. **Liveness** (`Liveness.lean`, `eventually_update`): under a fair schedule, if an update yields
   `Gi` whenever the routers it reads satisfy their `G`, and those hold eventually forever,
   then `Gi` holds eventually forever.
4. **Spanning tree** from the origin (computed in `Compute.lean`): the origin redistributes its
   connected route (`origin_step`); each other router selects a route for d once its parent does,
   because every route of U_parent for d passes export, import and next-hop resolution on the
   parent link (`linkOk`, `receive_step`; sessions advertise inactive routes, so best paths are
   exported). Induction on rank (`dest_stable`). Every edge router has a rank.

## Things that were not obvious
- The library's `Network.stepCheck` is **false** on these networks: `callOk` rejects
  community-set ACLs (`CommunitySetMatchExpr.acl`, which the "single community list" route maps
  produce), although the semantics never fails on them. `NoFailureX.lean` and `StepOkX.lean`
  copy the library files, add the ACL case, and suffix the names with `X`; `stepCheckX` holds.
- Full synchronous convergence of K20 is very slow in Lean (it covers all ~700 prefixes), so
  nothing here uses `converged`. The per-destination checks look at one prefix only.

## Files
- `NoFailureX.lean`, `StepOkX.lean`: updates never fail (ACL-aware copy of the library).
- `Compute.lean`: route lists (semi-naive closure), tree, `destCheck`, `netCheck`.
- `Check0..15.lean`: `native_decide` over 13 destinations each (indices j ↦ serverSubnet (j/10) (j%10));
  `NetCheck.lean`: `netCheck network`. They build in parallel in about 2 minutes wall time
  (about 11 minutes CPU).
- `Steps.lean`: lemmas about one update (export with advertise-inactive, origination via
  `localBest`/`evictSameSource`, next-hop resolution).
- `Liveness.lean`: generic eventual-stability lemmas.
- `Main.lean`: invariant, per-router steps, `dest_stable`.
- `Solution.lean`: the theorem.
