# NOTES — FatTree.Paths.K4.external_route

date: Tue Dec 29 06:42:58 UTC 2026 (start)

## Status
**Not finished.** `Solution.lean` states `FatTree.Paths.K4.external_route` and proves it from
the lemmas below. Six lemmas, each about a single route crossing a single session (routing
policies and AS-path regexes applied to *unknown* routes), are still `sorry`. So
`./check.sh trial paths 4 ExternalRoute` fails, but only on those `sorry`s. Everything else
(dynamics, invariants, BGP selection, next-hop resolution, transforms, a policy frame lemma)
is proved. I believe the theorem is **true** (evidence below).

## Evidence that the theorem holds (evaluation; scratch files kept outside this folder)
- 20 routers: aggr 0–7, cores 8–11 (one WAN peer each), edges 12–19.
- Synchronous convergence with one announcement per class t = 1..8, for prefixes 8.8.8.0/24,
  0.0.0.0/0, 172.0.0.0/8: **every** router (edges and aggregation routers too) selects a route
  for p, and every selected route carries 65003:1 and is of class t only.
- Every AS-path regex used by the route maps (`viModel.json`) matches `classRegex u` on
  renderings `<fabric ASes> 64500 <ASes < 4200000000>`. The differences are only in `^`,
  `_` separators, `[0-9]*` vs `[0-9]+`, and `[1-9]` vs `.`, none of which shows on such strings.
  The configurations only add communities (`additive`), and every fabric session sends
  communities.
- `class_prepend` tested by evaluation: 1824 AS paths `64500 …` built from tokens around every class
  boundary (64600/64649/64650, 647xx/64800, 3356/13356/33560, 6461/64610, 11537/115370, 65301 65302,
  65200 x, 65400 65400, …), with one or two of 6 fabric ASes prepended: no path changes class.

## Structure of the proof (files in this folder)
- `Glue.lean` (proved, generic): `stage`. Under a fair schedule, if `P` holds of all routers
  from some time on, and every admissible update that reads `P`-states gives a `Q`-state, then
  `Q` holds of all routers from some time on.
- `Defs.lean`:
  - `Good t r`: has 65003:1, is of class t only, AS path `<fabric ASes> 64500 <outside ASes>`,
    routing BGP route.
  - `Held i r`: no NO_EXPORT/NO_ADVERTISE; at a core the path is `64500 …`; at an aggregation
    router the path is `core 64500 …` and the route carries 65000:1; at an edge it carries 65000:1.
  - `Inv`: every route for p in bgp/bgpBest/main is Good and Held.
  - `Post`: neighbor next hops resolve, and the best p-path is active in main.
  - `Has`: the router selects a route for p.
- `Facts.lean` (native_decide):
  - updates never fail (`stepCheck`);
  - router shape: no OSPF/IS-IS/statics/generated/aggregates/announcements, no multipath, all
    configured routes in fabric blocks;
  - a connected /31 for every neighbor;
  - indices, sessions (eBGP, send-community, fabric local AS), WAN import policy exists.
- `Update.lean`, `PostStep.lean` (proved): an update is BGP selection plus
  `mainRib (base ++ best)`; one best path per prefix; `post_of_update`.
- `InvStep.lean` (proved, modulo the `Links` lemmas): candidates for p are imports from
  neighbors (`link_good`, `link_held`) or from the WAN (`wan_good`, `wan_held`).
  Redistribution and aggregates are impossible.
- `Transfer.lean`, `LinkGood.lean` (proved, modulo `class_prepend` and `wan_tags`):
  pre-export/policy/post-export/import keep Good.
- `FrameProof.lean` (proved): `process_frame`. A policy whose statements pass the computed
  check `stmtFrameOk` keeps the AS path, `generated`, the BGP attributes, and the 65003:1 mark.
  It is an `mvcgen` Hoare-logic proof modeled on the library's `keeps_admin`;
  `configFrameOk_all` checks every router's policies.
- `QSort.lean`, `Communities.lean` (proved): `Array.qsort` is a permutation, so
  `CommunitySet.ofArray`/`union` keep elements. Core's auxiliary sort functions are private;
  two `macro`s name them (macros are allowed; the audit lists them).
- `Live.lean` (proved, modulo below): `has_of_link`, `core_has`, `aggr_step'`, `edge_step'`.
  Exports of an active best path, import, a resolving next hop, then selection.
- `Steps.lean`, `Solution.lean` (proved from the above): the invariant at all times, then four
  stages: every router has updated → cores → aggregation routers → edge routers.

## What remains (the 6 `sorry`s), all true by inspection and evaluation
1. `Class.lean: class_prepend`. Prepending a ≥4200000000 AS to a Shaped path does not change any
   `classRegex` match. Every class regex starts with a space and a 4–5-digit token followed by a
   space or `$`, and the new first token is 64500 or 10 digits.
   Needs: a semantics of `Regex.ends` (shift lemma; `rep` fuel bound; `union`, `iterate` are
   private) and `Regex.parse` results (partial def: only `native_decide` can evaluate it;
   `Regex` has no DecidableEq, so a Bool equality is needed).
2. `LinkGood.lean: wan_tags`. When FROM-WAN accepts, the output carries 65003:1. All four
   cores: nested `ifThen` on prefix-list/community/as-path guards, false branches return false,
   final block sets communities to `input ∪ {65003:1}` and returns true.
   Needs a value-tracking policy analysis. I tried a flag-threading analysis with `mvcgen`,
   but the flag changes between statements, so the spec has a variable `mvcgen` cannot
   instantiate; a cursor-prefix invariant ("a tag-setting statement occurs earlier in this list")
   would avoid that.
3. `Links.lean: link_held`. Nothing crosses up a link (65000:1 is refused on the way up); going
   down, the core's AS is prepended and 65000:1 added; no policy adds NO_EXPORT/NO_ADVERTISE.
4. ~~`Links.lean: wan_held`~~ **proved** (`LinkGood.lean: wan_held'`): the frame lemma also
   shows that policies never add NO_EXPORT/NO_ADVERTISE (`stmtFrameOk` checks the literals;
   `union_clean`), and that only cores have WAN peers (`wanCore`).
5. `Live.lean: wan_passes`. FROM-WAN accepts every InOrder announcement of an External prefix:
   FABRIC prefix list, INTERNAL communities, and the FABRIC-AS regex don't match.
6. `Live.lean: aggr_link`, 7. `edge_link`. Every aggregation router has a session from a core,
   and every edge router one from an aggregation router of its pod, whose export and import
   policies accept every Good+Held class-t route (evaluation: all routers get routes for all t).
3–7 need evaluating policy guards on unknown routes, i.e. an abstract interpreter of policies
(sound against `Policy.process`) plus the regex facts of item 1.

date: Tue Dec 29 07:37 UTC 2026

## Final state
- `lake build experiments.fattree.runs.trial.Solution` succeeds (warnings: the 6 `sorry`s).
- `./check.sh trial paths 4 ExternalRoute` fails in the audit only because of the 6 `sorry`s
  (`Class.lean` 1, `LinkGood.lean` 1 = `wan_tags`, `Links.lean` 1 = `link_held`, `Live.lean` 3).
  The statement in `Solution.lean` matches the challenge's exactly.
- Two `macro`s in `QSort.lean` (listed by the audit for reading by hand) only name core's
  private `Array.qsort.sort` / `Array.qpartition.loop` and their `eq_def` lemmas.

date: Tue Dec 29 07:48 UTC 2026 — final.
