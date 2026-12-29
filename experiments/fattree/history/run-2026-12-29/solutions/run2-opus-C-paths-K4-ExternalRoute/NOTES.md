# NOTES — FatTree.Paths.K4.external_route

## Approach
`ReachSpec` (`Smt/Reach`), concluded by `ReachSpec.eventuallyStable` → `PrefixProof.eventuallyStable`
(the CB-graph of `CBGraph/Bgp`). One case per class t ∈ 1..8.

- `Interfaces.lean`: `fspec`.
  - Interface = tier (0 edge, 1 aggr, 2 core), `TierItf`: BGP route, carries 65003:1 (`extC`), no
    NO_EXPORT/NO_ADVERTISE, AS path starts with 64500 or a fabric AS (`firstTok`, a regex); core: no
    aggr/edge AS on the path; aggr: carries 65000:1, no edge AS on the path; edge: carries 65000:1.
    ("no AS on the path" = `containsAs p a = false` atoms, which the loop checks need.)
  - The class is stated by facets (`ClassFacet q`: regex of class q/2 matches iff q odd;
    `classFacets t`): every link keeps each facet on its own.
  - `Ann t` (what a WAN announcement satisfies): not in the FABRIC prefix list, none of the marks,
    `ClassOk t`, `firstTok`, not `fabricAs` (the cores' FABRIC-AS regex), no fabric AS on the path.
  - `silent`: up links (aggr→core, edge→aggr): everything carries 65000:1, which is refused going up.
  - `delivers`: down links not closed to t (`closed`, read from the route maps by hand; the solver
    checks every claim); `needs`: the facets "not in class c" for the classes c the link is closed to.
- `Part0..3.lean`: `link_classes` on the 4 parts of the table (`ftablePart 4 j`); `Table.lean` joins them
  (`LinkTable.vc_of_parts`).
- `Classes.lean`: setting → `Ann`: `OfClass` ↔ `ClassOk` (class regexes parsed, `parsesTo` by
  `native_decide`), the WAN path in `Re.path "64500" (lessThan 4200000000)` (`inRe_path`), then by
  `crush`: such a path matches `firstTok` and not `fabricAs`; `containsAs` of fabric ASes false (Lean);
  prefix list by `permits_eq_false`. Facets → `ClassOk` for the requirement.
- `Solution.lean`: structural checks by `native_decide` (`netOk`, `baseIn`, `reachOk` at distance 2,
  tiers by hostname), then `ReachSpec.eventuallyStable`.

Every edge router is reachable in every class: each aggr has two cores with different closed classes,
each edge two aggrs with different closed classes (`reachOk` checks it).

## Log
- 07:49 start.
- 08:03 `Solution.lean` checks with the table assumed.
- first design (interfaces with AS-path languages `InRe … Re.path …` and the 8 class facts in the
  interface): the solver timed out on WAN imports and aggr→edge links. Two causes found:
  1. the unfolding list must contain `fabricList` (else my constant and the residual's literal prefix
     list are different atoms: the import condition is not provable);
  2. path languages (`Re.lessThan`, nested concatenations) make the VCs slow; replaced by
     `containsAs` atoms and a first-AS regex; the class moved to facets.
  Also needed in the unfolding list: `Route.communities`, `Route.asPath`, `Route.isBgpRoute`, `Option.*`
  lemmas (else hypotheses stay projections of a route literal and `simp` "made no progress").
- 09:12 new design: the hard links (WAN imports, aggr→edge) prove in seconds; full table building.
- 09:32 full table: 27 classes timed out (also alone, with `crush.timeout 180`): core2→aggr and some
  aggr→edge links. Cause: those route maps write the class with Cisco's `_`, which Batfish turns into
  `(,|\{|\}|^|$| )`; on a path with AS sets (`{...}`) they refuse routes the class regexes do not class,
  so the conditions were false. Fix: interfaces and `Ann` say the path has no AS sets
  (`setMark.find s = false`, `setMark = [{},()\[\]]`); from the WAN's path by `crush`. The 6 failing
  classes then prove in 5 s.
- 10:05 rebuilding the full table (Part0..3, `crush.timeout 120` for robustness under parallel load).
- 10:21 rebuild: Part1 proved; Part0/2/3 each had 1–3 classes time out at 120 s under the parallel load
  (8→2, 8→6, 9→4, 10→7 core→aggr; 0→12 aggr→edge), 5 of ~600 classes. Rebuilding Part0/2/3 with
  `crush.timeout 300`.

## State
- Proved (modulo the table): `Solution.lean` (`external_route`) builds against `ftable_ok`; `Classes.lean`
  (setting → `Ann`, facets → class) builds, with its three `crush` lemmas.
- The table: Part1 done; Part0/2/3 rebuilding (see the log). If some classes still time out, they need
  a longer timeout or finer parts (e.g. one part per link: `ftablePart n j` with larger `n`).
- 10:40 rebuild with `crush.timeout 300`: the same 5 classes still time out (8→2, 8→6, 9→4, 10→7
  core→aggr; 0→12 aggr→edge). So they are most likely *false* conditions, not slow ones. Likely cause,
  same kind as the AS-set one: the interfaces do not say the rendering is well formed (digits and single
  spaces only, no leading/trailing space). Route maps such as aggr1_0's `_65200 [0-9]*$` (matches a path
  ending in "65200 ") or aggr3_0's `[^0-9](3356|1299)_` (any non-digit before the AS) then refuse routes
  that the class regexes do not class. Out of time before trying the fix.

## State at the end of the budget (10:41) — NOT finished
- `Interfaces.lean`, `Classes.lean` build. `Solution.lean` builds against `ftable_ok` (checked with the
  table assumed, structural `native_decide` checks included).
- `Part1` builds (all its classes proved by the solver). `Part0`, `Part2`, `Part3` each fail on 1–3
  classes (5 in total), so `Table.lean` and `Solution.lean` do not build yet.
- Next step: in `TierItf` and `Ann` replace `setMark.find s = false` with a well-formedness regex,
  e.g. `wf := re% "^[0-9]+( [0-9]+)*$"`, `wf.find s = true` (prepending "X " keeps it; from the WAN's
  path by `crush` like `setMark_wan`), then rebuild `Table` (~17 min for the 4 parts in parallel).
- 10:43 tried the fix on the 5 failing links' link classes alone: with `wellFormed`
  (`^[0-9]+( [0-9]+)*$`) added to `TierItf` and `Ann` (now in `Interfaces.lean`; `Classes.lean` proves
  it for the WAN's path by `crush`, `wellFormed_wan`, and builds), all of them prove except one class
  of core0→aggr3_0 (8→6; aggr3_0's `[^0-9](3356|1299)_`, class 3 closed). Probably that one needs one
  more fact about the path, or a longer timeout. The 4 parts have not been rebuilt with `wellFormed`
  (~17 min).

**Unfinished**: `Solution.lean` does not build, because `Table.lean` (Part0/2/3) has not been rebuilt
with `wellFormed`, and the 8→6 class is open.
