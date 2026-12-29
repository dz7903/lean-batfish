# NOTES — FatTree.Paths.K4.external_route

date: Tue Dec 29 05:43:18 UTC 2026 — start
date: Tue Dec 29 06:36:20 UTC 2026 — DONE: `./check.sh trial paths 4 ExternalRoute` passes (audit ok, comparator ok,
CB-graph found via ReachSpec.eventuallyStable → PrefixProof.eventuallyStable →
SystemCBGraph.eventuallyStable, solver axiom used).

## Approach
`ReachSpec` (LeanBatfishLib/Smt/Reach) with symbolic interfaces; `link_classes` proves the
link/import table with the SMT solver; `ReachSpec.eventuallyStable` (PrefixProof, CB-graph)
concludes.

- `Spec.lean`: `Itf` = (tier, class t); `Case` = t ∈ 1..8. Interface of a router: BGP route,
  not generated, routing; carries 65003:1 (and 65000:1 below the cores), not NO_EXPORT /
  NO_ADVERTISE; AS path rendering in a regular language by tier (core: `64500( N)*`, aggr:
  `4200100ddd 64500( N)*`, edge: `4200ddd1dd 4200100ddd 64500( N)*`, with N the numbers below
  4200000000, `Re.lessThan`); and in class t and no other, by the 8 parsed class regexes
  (`ClassOnly`). `M t`: the announcement is not permitted by the literal FABRIC prefix list,
  same community/path/class facts as above without the fabric tags. `delivers`: hardcoded per
  class (downward links open to the class), obtained by evaluating the transfer of a sample
  route in a scratch file outside the folder; the solver checks the claim.
- `Links1..8.lean`: `link_classes` per class of AS paths (`part j`, table filtered by
  `caseOf % 9 == j`); `Links0`: the empty part (native_decide on the link list);
  `Links.lean` joins them with `LinkTable.vc_of_parts`. ~4-5 min per part, in parallel.
- `Facts.lean`: closed checks (`netOk`, `reachOk` with 2 hops to the edges, `baseIn`,
  FABRIC lines within the fabric blocks, tiers by hostname, regex parsing) and the lemma
  `ClassOnly t render ↔ OfClass t r`.
- `Solution.lean`: setting → `M` (`hadm_of`, via `permits_eq_false`, `inRe_path`,
  `inRe_lessThan`), roots get announcements, interfaces → requirement.

## Lessons
- Communities in interfaces must be written as the residuals write them: `.standard 4259840001`
  (literal UInt32), not `downTag` (`UInt32.ofNat (...)`), which the solver sees as another atom;
  but `Bgp.noExport`/`Bgp.noAdvertise` must stay folded (pre-export uses the constants).
- The prefix list in `M` must be the literal FABRIC list (written out), not a lookup.
- When atoms mismatch, the solver times out (searching a string model) rather than saying sat.
- `exact` of facts about `ClassOnly` across defeq route forms can blow up in whnf; rewrite the
  path first.

## What remains
Nothing.
