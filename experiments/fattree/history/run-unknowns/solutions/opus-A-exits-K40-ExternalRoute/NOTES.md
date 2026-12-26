# Notes: FatTree.Exits.K40.external_route

- `date` start: Fri Dec 25 19:58:57 UTC 2026

## Analysis of the configurations (tools/analyze.js)
Abstract interpretation over community classes (DOWN, EXT=65003:1, tenants 1..8), all 36 tenant
sets S, 64000 directed sessions: every route for an external prefix carries EXT and exactly the
tenants S at every router (cores: no DOWN; aggr/edge: DOWN), and every edge router receives one.
So the theorem appears TRUE. (`date`: Fri Dec 25 20:05 UTC 2026)

## Approach
1. Policy fragment: a checker on route-map IR + a lemma that a checked policy's outcome depends only
   on the original route's communities (accept bit, communities added).
2. Safety invariant per tier, kept by every update (exports/imports of fabric links checked by
   `native_decide` on the abstract classes).
3. Liveness: cores always select a WAN route; aggrs then a core route; edges then an aggr route.

## Progress
- `Qsort.lean` (proved): `Array.qsort` keeps membership (uses two small `elab`s that name the
  private helpers of `Init.Data.Array.QSort.Basic`; they add nothing but `unfold` equation lemmas).
- `Abs.lean` (proved): abstract evaluator `absPolicy` of the route-map fragment and its soundness
  `process_abs` (outcome = accepted flag + list of writes); `contains_unionVal` for
  `set community ... additive`.
- `date`: Fri Dec 25 20:16 UTC 2026
- Abstract evaluator extended to calls/conjunctions (Batfish's peer export wrappers); `sound`
  proves `exec`/`eval` against it; `process_abs` for whole policies. All proved, no sorry.
- Obstacle found: the library's `Network.stepCheck` is false on these networks: `csmOk` rejects
  `CommunitySetMatchExpr.acl`, which every multi-entry Cisco community list becomes (`TENANTS`,
  `INTERNAL`, `BLOCK-*`). Fix: `NoFailureAcl.lean` and `StepOkAcl.lean` are copies of the library
  files (own namespaces) with an `acl` case added to `csmOk`/`csm_ok`; `stepCheck'` passes on k4.
- `Checks.lean`: computable checks `netCheckS N S` (per tenant set) — pass on k4 for all S, and
  on k40 for S = [2,5] (~12 s per S, interpreted).
- `date`: Fri Dec 25 20:30 UTC 2026
- `Transfer.lean` (proved): `link_compute` — a route of the sender's class over one session is
  rejected or arrives with the receiver's class (communities, AS path, next hop = sender's
  address); `wan_compute` for the WAN session at cores; `permits_external` (prefix lists of the
  fabric never permit an external prefix, bit-level lemma proved without bv_decide).
- `Safety.lean` (proved): invariant `Inv` (every route for p in bgp/bgpBest/main is of the tier's
  class; `AllFwd`), kept by every update (`inv_update`).
- `date`: Fri Dec 25 20:39 UTC 2026
- `Live.lean` (proved): `update_ready`, `update_has_core`, `update_has_link` (one update makes a
  router hold a best path for p, given a ready main RIB and a source).
- `Main.lean` (proved): temporal argument (`persist`, `uniform`, `fresh`), phases A (ready),
  B (cores), C (aggregation), D (edges); `eventually_stable` for any network passing the checks;
  `mem_allS`.
- End-to-end check on k4 (scratch file, same glue as `Solution.lean`): proved, axioms
  `propext, Classical.choice, Quot.sound` + native_decide aux axioms only.
- `Solution.lean`: glue for k40; the checks run in `CheckK40Step.lean` and 8 chunk modules
  `CheckK40C0..7.lean` (9 tenant sets each) so lake builds them in parallel.
- `date`: Fri Dec 25 20:47 UTC 2026

## Final status — DONE
- `lake build experiments.fattree.runs.trial.Solution`: builds (8 check chunks ~48 s each, in
  parallel). `./check.sh trial exits 40 ExternalRoute`: audit ok, comparator: "Your solution is
  okay!" (axioms: propext, Quot.sound, Classical.choice + native_decide aux axioms).
- Nothing remains. Hand-read items for the audit: the two `elab`s in `Qsort.lean` (they only build
  the private constant `Array.qsort.sort`/`qpartition.loop` and run `unfold` on it) and the
  `good` macro copied from the library into `NoFailureAcl.lean`.
- `date`: Fri Dec 25 20:49 UTC 2026
