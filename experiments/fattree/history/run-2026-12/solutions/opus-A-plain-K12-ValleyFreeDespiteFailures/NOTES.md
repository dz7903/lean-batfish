# NOTES — FatTree.Plain.K12.valley_free_despite_failures

Start: Fri Dec 18 01:41 UTC 2026. **Status: proved**; `./check.sh trial plain 12 ValleyFreeDespiteFailures`
reports "Your solution is okay!" (audit ok, comparator ok, kernel accepts). No sorry, no axioms
beyond propext / Quot.sound / Classical.choice / native_decide.

## Approach
- **Policy frame** (`AttrFrame.lean`): a copy of LeanBatfishLib's `Frames` (admin distance) for
  next hop, AS path, communities and receivedFrom: a policy without statements that write them
  keeps them. Used for `edge0_0`'s redistribution policy (its own route has an empty AS path).
- **Export policies** (`Lemmas.lean`, `process_simple`): Batfish's generated peer export policy
  `If (Call COMMON) ExitAccept ExitReject`, COMMON = `ReturnTrue`, accepts and changes nothing
  (proved by unfolding the interpreter). Plus generic facts: exports come from best paths;
  import without a policy; redistribution bound / attributes; `localBest` keeps each prefix;
  main RIB keeps routes of key (0,0); AS-path length & preference comparisons.
- **Checks by native_decide** (`Checks.lean`, `Walks.lean`): BFS distances `dist` to edge0_0,
  tiers, tier sequence `seqT` of shortest paths (valley-free at every edge router), per-session
  facts (eBGP, AS numbers, simple export policy, no import policy, no communities sent,
  advertise-inactive, allowRemoteAsOut always, connected route covering the peer), router facts
  (no aggregates / announcements / external peers / OSPF / IS-IS, multipath off, redistribution
  of non-origin routers excludes 10.0.0.0/24 via the policy-bound analysis), AS numbers
  injective, `tierOfAs`, `stepCheck`, and for every edge router 6 pairwise link-disjoint chains
  of increasing distance from edge0_0.
- **Safety** (`Step.lean`, `Inv`): every dst route in bgpBest has an AS path that is a walk to
  edge0_0 in the session graph (empty at edge0_0), with no communities. Preserved by every update
  (candidate classification `cand_cases`). Walk ⇒ length ≥ dist; a walk of length dist has tier
  sequence `seqT` ⇒ valley-free at edge routers.
- **Liveness** (`Live.lean`, `Origin.lean`, `Dynamics.lean`): `P i` = connected routes in main RIB,
  a dst route selected, all selected dst routes of AS-path length `dist i`. edge0_0 reaches P;
  a router reading (fresh) a P-neighbor one closer reaches P (shortest candidates dominate by
  AS-path length; `selectBgp_dominant`). Pigeonhole: ≤5 failed links miss one of the 6 disjoint
  chains; P spreads along it to the edge router. Uniform time over all routers.

## Milestones
- 01:50 AttrFrame.lean builds.
- 01:57 Checks.lean / Lemmas.lean build; all checks evaluate to true.
- 02:03 Walks.lean, Step.lean (invariant preserved).
- 02:08 Live.lean / Origin.lean (one-step progress).
- 02:10 Dynamics.lean, Solution.lean build.
- 02:12 check.sh: "Your solution is okay!".
