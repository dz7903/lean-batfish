# NOTES — FatTree.Exits.K40.external_route_despite_failures

## Timeline
- Fri Dec 25 23:39:29 UTC 2026 — start.

## Is the theorem true?
Config analysis (`cut_analysis.js`, a Node port of a parser of the route maps in `configs/`; run
`node cut_analysis.js ../../spec/exits/k40/configs 40`):
for every tenant set S (8 singletons + 28 pairs) and every edge router e of pod p, count the
aggregation routers a = aggr<p>_i such that the link a→e is open for S and at least one core of
group i has an open link to a for S. A failure (a link of F, or a core of W) kills at most one of
these (aggr, core) paths: their aggrs are distinct and their cores are distinct. So 7 failures
leave a working path when the count is ≥ 8.

Result: k=4: min 2 (>1), k=20: min 4 (>3), k=40: **min 8 (>7)**, tight (28 (S, edge) pairs
have exactly 8, e.g. S={2,5}, edge5_18). Also no route ever changes its tenant communities or
loses 65003:1 on the way down. So the theorem appears TRUE (no counterexample found).
Checked possible falsity sources: policy evaluation failures (only extended-admin community
matches and metric matches can throw on arbitrary routes; the fabric uses neither).

## Approach (proof)
1. `CommSet.lean`: membership in `CommunitySet.ofArray` (qsort is a permutation; core Lean has
   no lemma, and its helpers are private: the term elaborator `qsort_private%` only builds the
   constant naming their equation lemmas — no environment change).
2. `AbsComm.lean`: abstract evaluation of community expressions (input ∪ literals; literal
   matchers; set matchers from known memberships of the original route's communities). Sound.
3. `AbsPolicy.lean`: abstract interpreter of routing policies (`aCall`…) for Cisco-style
   policies, sound (`process_abs`): accept/reject is determined, output communities are
   "input ∪ L" or unchanged, network/next hop/protocol/admin/AS path unchanged.

## Milestones
- Sat Dec 26 00:0x UTC 2026 — CommSet, AbsComm, AbsPolicy proved (no sorry).
4. `Moves.lean`: export/import facts from the abstract runs (`export_spec`, `import_spec`) and
   acceptance for liveness (`export_some`, `import_some`).
5. `NoFailureAcl.lean`, `StepOkAcl.lean`: copies of the library's `NoFailure`/`StepOk`, with
   community-list ACLs (`CommunitySetAcl`) supported by `csmOk` (the library's check rejects
   them, and every core's FROM-WAN uses them, so the library's `stepCheck` is false here).
   Namespaces `FatTreeProof.NF(.SO)`; they import `LeanBatfishLib` so that auxiliary
   declarations are shared rather than duplicated.
6. `Checks.lean`, `Fabric.lean`: per-link checks (`linkSafeB`, abstract export+import for the
   10 communities tested), per-router checks (`routerSafeB`), invariant `Inv` (every route for
   p at a router of tier τ is `Good τ S`: BGP, known memberships, AS-path shape) and
   `update_inv`: one update keeps it.
- Sat Dec 26 00:2x UTC 2026 — safety of one update proved (`update_inv`), modulo the native
  checks. `linkSafeB` over all k40 links × 36 tenant sets evaluates in ~75 s natively.
7. `Live.lean`: one update gets a route for p (`update_best_link`: from a neighbor over an open
   link, `update_best_wan`: from the WAN at a core), using connected routes (key 0) kept in the
   main RIB for next-hop resolution (`HasBase`).
8. `Runs.lean`: `eventually_of_updates` (a live router whose updates after T all satisfy Q
   satisfies Q from some time on) and a pigeonhole lemma.
9. `Final.lean`, `Main.lean`: witnesses (aggr j, core c) per edge router and tenant set, ≥ 8 of
   them with distinct aggrs/cores (`liveCheck`); `main_generic`: the property for any network
   passing `stepCheck` (ACL version), `safeCheck`, `liveCheck`, `selfCheck` (no self links).
   Tenant sets are normalized to `tenantSets` (36 sorted lists).
10. `Check40.lean`: the four checks by `native_decide` on the k40 model. `Solution.lean`.
- Sat Dec 26 00:30 UTC 2026 — `main_generic` proved, no sorry. Waiting on native checks.
- Sat Dec 26 00:37 UTC 2026 — `Check40` builds: all four checks are true on the k40 model
  (≈10 min of `native_decide` evaluation; `stepCheck` alone ≈ 4 min interpreted).
- Sat Dec 26 00:51 UTC 2026 — **DONE.** `./check.sh trial exits 40 ExternalRouteDespiteFailures`:
  audit ok, comparator: "Lean default kernel accepts the solution / Your solution is okay!".

## Status
Proved, no sorry, no axioms beyond propext/Quot.sound/Classical.choice and native_decide's.
Nothing remains. Notes for a reader:
- "To read by hand" items in the audit: `elab "qsort_private%"` in `CommSet.lean` (only builds
  the constant of a private equation lemma of `Array.qsort`'s helpers) and the `good` macro
  copied from the library's `NoFailure.lean`.
- Building `Check40` takes ≈ 10 min (four `native_decide` checks over 2000 routers).
