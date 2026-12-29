# NOTES — FatTree.Paths.K4.external_route

date: Tue Dec 29 02:36 UTC 2026 — start

## Is the theorem true?
Evidence that it holds (no counterexample found):
* Read all 20 configs. Every route for p comes from the WAN via a core (FROM-WAN adds 65003:1,
  keeps the path). It goes down only: cores tag 65000:1 toward aggrs, aggrs tag toward edges,
  and every upward export (aggr TO-CORE, edge TO-AGGR) denies 65000:1. No route map removes
  communities or rewrites AS paths (all `set community ... additive`), so every route for p
  keeps 65003:1. Its AS path is fabric ASes (42xxxxxxxx) prepended to the WAN path, which
  keeps it in class t (all class regexes start with " <digits>" that cannot match at " 64500").
* Closed links, down direction (class blocked):
  pod0: c0-a0_0:4  c1-a0_0:1  c2-a0_1:8  c3-a0_1:2  a0_0-e0_0:2  a0_0-e0_1:4  a0_1-e0_0:4  a0_1-e0_1:7
  pod1: c0-a1_0:7  c1-a1_0:8  c2-a1_1:2  c3-a1_1:8  a1_0-e1_0:7  a1_0-e1_1:5  a1_1-e1_0:2  a1_1-e1_1:4
  pod2: c0-a2_0:5  c1-a2_0:2  c2-a2_1:2  c3-a2_1:4  a2_0-e2_0:5  a2_0-e2_1:1  a2_1-e2_0:3  a2_1-e2_1:8
  pod3: c0-a3_0:3  c1-a3_0:8  c2-a3_1:3  c3-a3_1:7  a3_0-e3_0:1  a3_0-e3_1:6  a3_1-e3_0:6  a3_1-e3_1:7
  For every class t and every edge there is an open core->aggr->edge path.
  Every filter regex (Batfish's translation, in export/viModel.json) matches only paths of its class.
* Simulation (scratch file /tmp/scratch/Sim.lean, not part of the solution): synchronous
  convergence with one concrete announcement per class: every router selects one route for p,
  all with 65003:1, all in class t, for t = 1..8.
* `network.stepCheck = true` (native_decide, Basic.lean): router updates never fail.

## Proof plan
1. Invariant (holds at all times): every route for p in main/bgp/bgpBest of any router has
   externalTag and is OfClass t. Needs: (a) a frame lemma that the fabric's policies never
   change AS paths or drop communities; (b) FROM-WAN adds 65003:1; (c) regex lemma: prepending
   a fabric AS keeps the class; (d) a predicate version of LeanBatfishLib's `Blocks.step_block`
   (it only handles finite sets of routes `U`; here AS paths/communities are arbitrary).
2. Liveness: after every router has updated once, main RIBs hold connected routes (next hops
   resolve); then cores always hold a WAN route for p; then the open aggrs; then every edge.
   Needs symbolic evaluation of the import filters on arbitrary class-t routes, i.e. regex
   inclusion facts (filter regex match => class regex match) on rendered AS paths.
3. Fairness bookkeeping (generic).

## Status

date: Tue Dec 29 02:56 UTC 2026 — milestone: whole proof assembled (Draft.lean builds), the
only `sorry`s are the 5 single-route policy facts in Policies.lean:
* `link_fits` (P1): export over any link then import keeps a route for p in `U`
  (externalTag, class t, fabric-prefixed WAN path shape, BGP route, routing).
* `wan_fits` (P2): a WAN import for p is in `U`.
* `wan_accept` (P4): a core accepts every in-order WAN announcement for p (next hop = peer).
* `aggr_open`/`edge_open` (P3): every aggr (edge) has a link from a core (aggr) that passes
  every route for p in `U`.
Files: Fair.lean (fairness lemma), Steps.lean (updates never fail, connected routes),
Defs.lean (U, InvS, network facts by native_decide), Inv.lean (invariant step),
Live.lean (receiving routes), Draft.lean (main theorem from the above).

date: Tue Dec 29 03:10 UTC 2026 — invariant refined per tier (`U t i r` in Defs.lean): the
fabric ASes prepended to a route at router i are ASes of routers above i (`upAses`: none at
cores), routes below the cores carry 65000:1, and none carries NO_EXPORT/NO_ADVERTISE. Without
this, P3 is false (the receiver's own AS could be on the path, and import refuses loops).
Draft.lean builds; only the 5 policy facts in Policies.lean remain `sorry`.

### What the 5 policy facts need (not done)
* A symbolic executor for the policies: they all fit a tiny route-map language
  (`ifThen g [traceable [returnFalse]] rest` | `ifThen g [traceable (sets ++ [returnTrue])]
  [returnLocalDefaultAction]` | `traceable (sets ++ [returnTrue])`, sets = setLocalPreference /
  setMetric literal, setCommunities (union input literal)), behind the export wrapper
  `ifThen (conjunction [call COMMON, call X]) [exitAccept] [exitReject]`.
  Plain `simp` unfolding of `exec`/`eval` loops (it unfolds inside loop bodies); `rfl` works on
  closed parts; pointwise unfolding lemmas such as
  `callPolicy (f+1) ⟨n, #[s]⟩ ctx st = match exec f s ctx st with ...` are provable with
  `simp only [callPolicy, List.forIn_toArray, List.forIn_cons, List.forIn_nil]` + case split
  (tested in /tmp/scratch/Simp3.lean). The kernel cannot reduce `network` (opaque hints),
  and RoutingPolicy has no DecidableEq (nested inductive, deriving fails), so policy shapes
  must be checked by a Bool matcher (native_decide) with a soundness lemma.
* Community sets: `CommunitySet.ofArray` sorts with `Array.qsort`, whose helpers
  (`qsort.sort`, `qpartition.loop`) are private in core with no lemmas, and `open private`
  does not exist in this Lean. Proving `x ∈ qsort as lt ↔ x ∈ as` (needed for 65003:1 and
  65000:1 being kept/added) requires reaching the private constants (e.g. a term elaborator
  building `mkConst` of the private name; `elab` is allowed but flagged for reading).
  The rest of the proof (swap_perm + functional induction) is drafted in QSort.lean.
* Regex facts on rendered AS paths (no regex semantics exists in the library):
  - for each class regex, prepending a fabric AS (10 digits starting 42) and a space does
    not change the match on a path starting with 64500 (all class regexes start with a space
    and digits that cannot match at " 6450");
  - FABRIC-AS `(_)42[0-9]{8}(_)` does not match a WAN path (all ASes < 4200000000);
  - for each of the ~28 filter regexes on the down links (list in viModel.json), a match
    implies a match of the class regex of the class the link is closed to.
  Plan: a relational semantics of `Regex.ends` (soundness is a plain induction; the repetition
  case needs the BFS argument of `iterate` for completeness), then either per-regex proofs
  or a checker by derivatives over the alphabet {0-9, space}.

date: Tue Dec 29 03:26 UTC 2026 — policy executor done:
* QSort.lean: `mem_qsort` (x ∈ qsort as lt ↔ x ∈ as), reaching core's private helpers
  through `privConst%` (a term elaborator that only builds the existing private constant;
  audit lists it under "read by hand"). Comm.lean: `contains_ofArray`.
* RM.lean: route-map fragment `RM` (permit sets | deny guard rest | permitIf guard sets),
  `exec_rm`, `process_rm` (import policies), `process_wrap` (export wrapper with COMMON and
  the route map), all for Cisco contexts (`mkCtx`).
* Shape.lean: `toRM` matcher with `toRM_sound`; every import/export policy of every link and
  FROM-WAN fits (checked by evaluation in scratch).

date: Tue Dec 29 03:47 UTC 2026 — milestone: everything is proved except 4 regex facts.
`lake build experiments.fattree.runs.trial.Draft` builds; the only `sorry`s are in Facts.lean:
* `class_prepend`: prepending a fabric AS (and a space) to a rendered path `F ++ 64500 :: asns`
  does not change whether a class regex (`classRegex u`) is found.
* `fab_wan`: FROM-WAN's FABRIC-AS regex is not found in a WAN path (all ASes < 4200000000).
* `filter_sound`: each of the 25 filter regexes of the down links (`filterTable`), when found
  in a rendered fabric path, implies the class regex of its class is found.
* `dotstar`: `.*` is found in every string.
Files added since 03:26: Session.lean (export/import over a session = pre/post-export around
the route map), Outcome.lean (`rmOutcome`: route map outcome from guard values), Wan.lean (P4
`wan_accept'`, FROM-WAN guards: prefix list via bit lemma `or_mask_and`, INTERNAL community
list, FABRIC-AS), Open.lean (class-aware guard values `gvT`, `permits_eq`, `preExport_some`,
`postExport_facts`), Pass.lean (P3: `passes_of_link`, `aggr_open`, `edge_open`, checked for
all 8 classes by `openCheck` (native_decide)), Frame.lean (P2 `wan_fits'`, community sets
through route maps), Link.lean (P1 `link_fits'`: upward links refuse 65000:1, downward links
keep `U`; checked on all 32 links by `linkCheck`).
Solution.lean is NOT written: the theorem is not proved until the 4 facts are.

date: Tue Dec 29 03:53 UTC 2026 — `dotstar` proved (RegexBasics.lean: rfl-equations for the
matcher's private helpers through `rxPriv%`, `mem_union`, `iter_acc`); `filter_sound` reduced to
its semantic half `filter_imp` (the "never errors" half follows from `tableParse`, by
evaluation). Solution.lean states the theorem and derives it from Draft.lean; it builds, but
`./check.sh trial paths 4 ExternalRoute` fails on the 3 remaining `sorry`s in Facts.lean.

## Final state

PROVED (in Lean, no sorry): everything except 3 statements about regexes on rendered AS paths.
REMAINING (Facts.lean, all believed true; fuzz-tested by evaluation in /tmp/scratch/Fuzz.lean):
1. `class_prepend u a F asns`: for a fabric AS `a`, `regexFind (classRegex u)` gives the same on
   the renders of `a :: F ++ 64500 :: asns` and `F ++ 64500 :: asns`.
2. `fab_wan asns`: `regexFind fabRegex` is `ok false` on the render of `64500 :: asns` when all
   of `asns` are below 4200000000.
3. `filter_imp`: for each of the 25 filter regexes of `filterTable` (with its class `u`), a match
   on the render of `F ++ 64500 :: asns` implies a match of `classRegex u`.

How to finish them (plan): give `Regex.ends` a relational semantics (soundness: j ∈ ends → Sem,
straightforward by induction using `mem_union`; completeness for repetitions needs the BFS
argument on `iterate`: after `min` rounds the frontier only holds new positions, and positions
are bounded by the string size). Then either prove the 3 facts by hand on the token structure of
`" ".intercalate (L.map toString)`, or (better for 25 regexes) write a checker by derivatives
over the alphabet {0-9, space} with a small automaton for rendered paths, prove it sound against
the semantics, and run it by `native_decide`. `fab_wan` additionally needs: a 10-digit decimal
string starting with "42" denotes a number ≥ 4200000000 (`Nat.toDigits`).

Structure of the proof (Draft.lean):
* invariant `InvS p t i` (Defs.lean): every route for p held by router i is in `U t i`
  (65003:1, class t, fabric ASes of routers above i prepended to a WAN path, BGP route,
  routing, no NO_EXPORT/NO_ADVERTISE, 65000:1 below the cores); kept by every update
  (`inv_update`, Inv.lean) from P1 (`link_fits`) and P2 (`wan_fits`).
* liveness by levels with `eventually_step` (Fair.lean): connected routes (`conn_update`), then
  cores select p (`recv_wan` + P4 `wan_accept`), then aggrs, then edges (`recv_link` + P3
  `aggr_open`/`edge_open`).
* policies: every policy on every link and FROM-WAN is a route map of the `RM` fragment
  (Shape.lean, checked by native_decide); `exec_rm`/`process_rm`/`process_wrap` (RM.lean) say
  what the interpreter does with it; per-link checks `linkCheck`/`openCheck`/`wanCheck` are
  computed by native_decide and turned into P1–P4 with the regex facts.

date: Tue Dec 29 04:02 UTC 2026 — fuzz test of the 3 open facts (/tmp/scratch/Fuzz.lean, by
evaluation, not part of the solution): 3000 random paths (0–2 fabric ASes, 0–5 WAN ASes drawn
from boundary values such as 64599/64600/64649/64650, 3356, 13356, 33560, 6461, 64610, 11537,
65200, 65201, 65301, 65302, 65400, 4199999999, 42, 4200), all 8 classes × 12 fabric ASes for
`class_prepend`, all 25 filters for `filter_imp`, and FABRIC-AS: no counterexample.

Conclusion: the theorem is not fully proved. Everything is formalized and checked except the
three regex facts in Facts.lean; `./check.sh trial paths 4 ExternalRoute` fails only on those
`sorry`s (the audit also lists the `privConst%`/`rxPriv%` elaborators and the `mono_simp` macro
for reading by hand: they only build references to existing private constants / call simp).
