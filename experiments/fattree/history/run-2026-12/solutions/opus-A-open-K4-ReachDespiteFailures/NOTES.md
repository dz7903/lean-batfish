# NOTES — FatTree.Open.K4.reach_despite_failures

- start: Thu Dec 10 04:08:42 UTC 2026
- Thu Dec 10 04:16:49 UTC 2026: Reject.lean and Block.lean compile.
- Thu Dec 10 04:25:57 UTC 2026: Solution builds; `./check.sh trial open 4 ReachDespiteFailures`
  reports "Your solution is okay!" (kernel accepts; only standard axioms + native_decide).

## Status
**Proved, no `sorry`.** Nothing remains.

## Approach
Files (all in this folder):
- `Reject.lean` — a policy whose only statement is `if match prefix-list L then return false
  else …` rejects every route whose network L permits (symbolic unfolding of the evaluator);
  hence `importRoute_rejects`. Used for the cores' `FROM-WAN` (INTERNAL = 10.0.0.0/8 le 32).
- `Block.lean` — copy of the library's `bgpCandidates_block`/`bgpStep_block`/`step_block`
  where, instead of finite menus of external announcements, every import from an external peer
  must give no route in the block (`step_blockOpen`).
- `Eventually.lean` — run-level lemmas: if a live router eventually reads states satisfying Q
  and every (admissible) update on Q gives P, then eventually always P; fresh links make reads
  eventually recent; finite conjunction of eventual facts.
- `Live.lean` — router-level lemmas: `update_mainOk` (connected routes, key (0,0), always in
  the main RIB, so link next hops resolve), `has_of_link` (a neighbor's dst best path crosses a
  checked link and yields a dst best path), `has_of_origin` (edge0_0 originates dst),
  `cands_protocol` (dst candidates are never connected routes; needed because U of edge0_0
  holds its connected dst route, which is not exportable).
- `Data.lean` — computed data and one `native_decide` (`allChecks_ok`): `U` (closure of dst
  routes per router, fixpoint after 6 rounds), `goodPairs` (links where every U route is
  exported/imported with resolvable next hop), `reach` (closure from edge0_0 avoiding failed
  pairs); checks: stepCheck, blockRouterCheck with U, router indices, external import shape,
  every U dst route is FromOrigin, no self links, no dst announcements/aggregates, edge0_0
  originates dst, and every edge router is reached for F = [] and for each of the 20×20
  possible failed pairs.
- `Solution.lean` — safety invariant (`KeepsBlock blk U` at all times ⇒ FromOrigin of every
  selected dst route), liveness by `reach_sound` induction, assembly.
