# Notes: Company.Regions.K4.external_route

date: Tue Dec 29 14:39:59 UTC 2026 — start

## Exploration
- Read spec, semantics (Router.update, policies, regex engine), library lemmas.
- Simulating the network (synchronous iteration from empty tables) with one announcement
  per gateway, for each class t, to see whether every branch router gets a route.

## Findings
- Simulation with valid paths of each class: every branch router gets a route; the theorem
  looks true. (Careful: paths with ≤ 2 ASes after 64500 are also of class 2.)

## Plan
1. Abstract interpreter of routing policies (PolicyAbs.lean) with soundness (PolicySound.lean):
   for each way a policy can end, whether it can happen and whether the output then carries
   65003:1; frame: accepted statements keep the AS path and the original communities.
2. Regex decision procedure for the AS-path regexes on renderings of valid paths.
3. Router-level invariant (safety) and liveness by levels gw → hub → dist → br.

date: Tue Dec 29 15:18 UTC 2026 — policy abstract interpreter proved sound (PolicySound.lean).
date: (see git-less log) — QSort.lean: membership in `CommunitySet.ofArray` (copy of `qsort`, equal by
  `with_unfolding_all rfl`). RegexCopy/RegexEq: `Regex.find` equals a copy whose auxiliary functions
  are public (the originals are private; three term elaborators `regexIterate%` etc. only build the
  constants, to state the equalities).
- RegexSem.lean: relational semantics `M`, `ends` computes it (BFS proof of `iterate`).
- RegexAuto.lean: Antimirov derivatives, `Regex.find r Z = simFinal r (fold simStep)` on strings
  of digits/spaces (`find_sim`).
- RegexCheck/RegexPath: automaton over renderings of valid paths × regex simulations; reachable
  states computed and checked (`checkAll`); `run_path` connects it to `render (pre ++ 64500 :: asns)`.
- RegexFacts/Facts: classes do not depend on network prefix (`class_check`); meanings of the 20
  distinct AS-path access lists (`AclM`, `acl_sound`); community-set expressions (`csm_sound`);
  OWN prefix list rejects external prefixes (`permits_own`); `factsOk_of`.
- Policy frame extended: output communities ⊆ original ∪ L (literal communities), generated and
  next hop kept. A copy of the interpreter tracking 65000:1 (PolicyAbsD/PolicySoundD).
date: Tue Dec 29 16:00 UTC 2026
- NetDefs/NetSafety: invariant `Inv` (routes of p: 65003:1, no NO_EXPORT/NO_ADVERTISE, class,
  path = network ASes from higher tiers ++ 64500 ++ asns, 65000:1 below the gateways) preserved
  by every update (`inv_update`), from checks computed on the network (`netCheck`).
date: Tue Dec 29 16:16 UTC 2026 — safety done; liveness and the temporal argument remain.

## Result
date: Tue Dec 29 16:26 UTC 2026 — **proved**. `./check.sh trial regions 4 ExternalRoute`:
"Your solution is okay!" (audit ok; only `propext`, `Quot.sound`, `Classical.choice` and the
native_decide axioms).

### Structure of the proof (files in this folder)
- `PolicyAbs`/`PolicySound` (and the copy `PolicyAbsD`/`PolicySoundD` tracking `65000:1`):
  abstract interpreter of routing policies with an oracle for atomic guards (`Facts`), proved
  sound against the interpreter with `mvcgen` (`sound`, `process_sound`).
- `QSort`: membership in `Array.qsort`/`CommunitySet.ofArray` (copy of `qsort`, equal by
  `with_unfolding_all rfl`).
- `RegexCopy`/`RegexEq`: copy of the private matcher functions, proved equal; the three
  `elab`s (`regexIterate%`, …) only build the private constants to state the equalities.
- `RegexSem` (relational semantics, `ends` correct), `RegexAuto` (derivatives, `find_sim`),
  `RegexCheck`/`RegexPath` (automaton for renderings of valid paths, reachable product states
  checked), `RegexFacts`/`Facts` (class invariance under prefixes, meanings of the 20 access
  lists, community and prefix-list facts, `factsOk_of`).
- `Transform`: export/import preserve the route properties; `NetBase`: exports, candidates.
- `NetDefs`/`NetSafety`: invariant `Inv` kept by every update (`inv_update`).
- `NetLive`: next hops resolve after an update (`ready_update`), gateways get a route from the
  WAN (`gw_live`), every other router from a parent along a link checked for the class
  (`child_live`).
- `Temporal`: eventually-forever under fair schedules; `Final`: induction on tiers, `main`.
- `Solution`: the checks by `native_decide` (about 1 min) and the theorem.
