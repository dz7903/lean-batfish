# NOTES — FatTree.Exits.K4.external_route

**Status: PROVED.** `./check.sh trial exits 4 ExternalRoute` passes (audit ok, comparator:
"Your solution is okay!"; axioms: propext, Quot.sound, Classical.choice + native_decide aux).

## Timeline
- 09:07 started; explored library and model.
- 09:15 plan written; 09:31 symbolic policy evaluator + soundness done.
- ~09:38 found library `Network.stepCheck` false; copied NoFailure/StepOk with ACL support.
- 09:44 safety invariant (update_inv) proved; 09:50 liveness step lemmas; 09:54 Solution builds.
- Fri Dec 25 09:56:10 UTC 2026: check.sh passes.

## Approach
1. **Communities** (Comm.lean): `CommunitySet.ofArray` sorts with `Array.qsort`, whose helpers
   are private in core with no lemmas. Comm.lean names the private constants
   (`Array.qsort.sort`, `Array.qpartition.loop` and their existing `eq_def` theorems) with four
   small term `elab`s (`mkConst` of the mangled private name — no environment change), and proves
   qsort is a permutation, hence membership in `ofArray` / `union`.
2. **Symbolic evaluation of policies** (Sym.lean): a deterministic evaluator for the fragment
   used by the configs (if/traceable/return/exit, set local-pref/metric literal, set communities
   = input ∪ literal, community-list guards incl. ACLs, prefix-list guards known not to match,
   calls, conjunctions), given what is known of the route's communities (`Know`). Soundness by
   fuel induction with `mvcgen` (SymSound, SymLoops, SymExec; pattern of the library's Accept.lean):
   `process_sym`. Trick: spec ghosts are a `Ghost` structure so mvcgen leaves them as goals
   instead of filling them by assumption.
3. **Checks by evaluation** (Net.lean, Facts.lean, `native_decide`): for all 255 tenant masks,
   every session keeps the route-level invariant (`sessCheck`), WAN imports give core routes
   (`wanCheck`), and live links (`liveCheck`: accepted both ways, no AS loop) exist into every
   aggregation/edge router from the tier above. Plus shape facts (no OSPF/IS-IS/statics/
   aggregates/multipath/add-path, base routes inside fabric blocks, send-community, eBGP...).
4. **No failures**: the library's `Network.stepCheck` is *false* because `callOk` rejects ACL
   community-set matches (core FROM-WAN). NoFail.lean / StepOk2.lean are copies of
   LeanBatfishLib NoFailure / StepOk (namespaces `LeanBatfish.Policy.NF`, `LeanBatfish.NF2`)
   whose `csmOk` also accepts ACLs; their `stepCheck` evaluates true => updates never fail.
5. **Safety invariant** (Transfer, Wan, Fabric, Step): per router, routes for p in bgp/bgpBest
   satisfy `RG` (BGP route, communities as known for its tier: tenants of S, external mark,
   DOWN below cores, no NO_EXPORT/NO_ADVERTISE; AS path ok for its tier; routing), main-RIB
   routes for p are best paths, all routes forwarding. `update_inv`, then `inv_always`.
   FABRIC prefix lists permit no External prefix (Fabric.lean, bit lemma on UInt32).
6. **Liveness** (Live, Main): an update whose own read state has its connected routes and which
   has a candidate selects an active best path (`step_route`); cores get the WAN announcement
   (`cand_core`); over a live link a sender with a route gives a candidate (`cand_link`).
   Fairness: cores, then aggregation routers, then edge routers hold routes from some time on
   (`all_eventually`). Actually every router gets a route, whatever the tenants.

## Notes
- h2 (S.length ≤ 2) is not needed: all checks pass for every nonempty tenant set.
- Files: Comm, Sym, SymSound, SymLoops, SymExec, NoFail, StepOk2, Net, Transfer, Fabric, Wan,
  Facts, Step, Live, Main, Solution.
