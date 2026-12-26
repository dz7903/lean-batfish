# NOTES — K40 external_route_despite_failures

- start: Fri Dec 25 21:56:47 UTC 2026
- milestone: Fri Dec 25 23:26 UTC 2026 — everything proved except `Trial.QsortMem`.
- milestone: Fri Dec 25 23:29 UTC 2026 — `QsortMem` proved (`Qsort.lean`); `Solution.lean` proves
  `FatTree.Exits.K40.external_route_despite_failures` with the challenge's statement.

## Is the theorem true?
Yes as far as I can tell (and now proved modulo `QsortMem`). Analysis of the configs: every
up-direction session denies routes tagged DOWN (65000:1) on one side; for every edge router
and tenant set S, at least 8 aggregation routers of its pod have an open aggr->edge link and
an open core->aggr link (minimum exactly 8, e.g. edge5_18, S={2,5}); these 8 chains are
router-disjoint, so 7 faults miss one.

## Status
`Solution.lean` builds and proves the challenge theorem (no sorry, audit ok; `Qsort.lean`
contains `elab` declarations, listed by the audit for reading by hand, see below).
`check.sh` result: see the end of this file.

`Qsort.lean`: `CommunitySet.ofArray` (used by `set community ... additive`) sorts with
`Array.qsort`, implemented by the private core functions `Array.qsort.sort` and
`Array.qpartition.loop`, with no lemma in core. Private names cannot be written in source, so
two term elaborators only build `mkConst` of these existing constants and two tactics unfold
them with core's standard `Lean.Meta.unfoldTarget` (what `unfold` does). No declaration is
added by my code; the proofs (`qloop_perm`, `qpartition_perm`, `qsort_sort_perm`, `qsortMem`)
are ordinary kernel-checked proofs that both functions only swap elements.

## Architecture (all in this folder)
- `Graph.lean`: the CB-graph (`SystemCBGraph`, index Bool: conn / has-route), its
  connectivity despite failures by pigeonhole over certificates of 8 router-disjoint chains
  (library `exists_untouched`), `of_facts`: challenge statement from local `Facts`.
  Conclusion via `SystemCBGraph.eventuallyStableExcept`.
- `Cert.lean`, `CertCheck.lean`: `op S u v` (a representative route passes the session),
  chains `pick`, `certAll` checked by `native_decide` for the 72 tenant lists.
- `PolicyAb.lean`: `ab` evaluates the policy fragment from community memberships `ν` and
  prefix-list results `π`; `process_ab`: the interpreter agrees (fuel induction; loops via
  list equations). Congruence in `ν` (`ab_congr`), in `π` (`ab_congr_pi`), monotonicity in
  fuel (`ab_mono_le`), totality on the fragment (`ab_isSome`, `process_ok_frag`).
- `StepOk2.lean`: updates never fail (`update_ok'`) from `stepCheck'` (library `step_ok`
  unusable: `callOk` rejects community ACLs, which these configs use).
- `Inv.lean`, `Live.lean`: generic in the network: invariant preservation (`inv_update'`),
  next-hop resolution (`conn_update'`), converged predicates (`core_root'`, `down_edge'`),
  from per-session facts.
- `Reduce.lean`, `ChecksProof.lean`: `Facts` from `SessionFacts` + computed `Checks`.
- `Comms.lean`: membership in `CommunitySet.ofArray`, from `QsortMem`.
- `Session.lean`: export/import pipelines through `ab` (`export_view`, `import_view`, ...).
- `Good.lean`: the class of good routes (memberships of tenants/DOWN/EXT/NO_EXPORT/
  NO_ADVERTISE, AS ranks), `pipeC` (abstract session check), `transfer_core`, `live_core`,
  `wan_core`; `Fabric.lean`: the FABRIC prefix list never permits an external prefix
  (bit-vector lemma).
- `Final.lean`, `CheckS0..3.lean`, `CheckW.lean`, `SessFacts.lean`, `Assemble.lean`:
  per-session checks by `native_decide` (36 canonical tenant sets, ~3 min each module in
  parallel), and `sessionFacts`.

## Lessons
- State lemmas for a generic network `N`/generic configs; mixing `Fin n` / `Fin network.size`
  forms or matchers over network data makes the kernel unfold the 700 MB `network` term
  ("deep recursion"). Define helper functions (`pipeC`, `polsOk`, `passesG`) generically.
- Never `pkill -f` with a pattern that also matches your own shell command.
Fri Dec 25 23:26:36 UTC 2026
Fri Dec 25 23:29:04 UTC 2026

## check.sh (Fri Dec 25 23:30 UTC 2026)
`./check.sh trial exits 40 ExternalRouteDespiteFailures`: audit ok (Qsort.lean's four `elab`s
listed for reading by hand), build ok (~5 min from scratch incl. native_decide checks:
CertCheck ~95 s, CheckS0..3 ~3 min each in parallel), comparator: "Your solution is okay!",
uses-cbgraph: SystemCBGraph.eventuallyStableExcept via `of_facts`.

## What is proved, in one paragraph
For every external prefix p, tenant list S, failed links F and cores W with |F|+|W| ≤ 7, the
requirement is eventually stable under schedules fair except on F. The CB-graph has a `conn`
root at every router, a `has` root at every core outside W, and a `has` edge over every link
that a representative route of the tenant class crosses; each edge router has ≥ 8
router-disjoint chains, so some chain avoids all faults. Invariant: every route for p in a
router's tables carries externalTag, exactly the tenants S, DOWN iff the router is not a core,
no NO_EXPORT/NO_ADVERTISE, AS path ranks above the router's tier, and every route is usable
for forwarding. Session behaviour on symbolic routes comes from the policy evaluator `ab`
(proved equal to the interpreter on the fragment these configs use) plus per-session checks.
Fri Dec 25 23:31:03 UTC 2026
