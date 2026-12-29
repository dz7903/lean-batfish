# NOTES — FatTree.Paths.K4.external_route

date: Tue Dec 29 04:14:31 UTC 2026 (start)

## Status (05:45)

The whole proof is written and builds (`lake build experiments.fattree.runs.trial.Solution`), with
the conclusion taken from the CB-graph theorem `PrefixProof.eventuallyStable` (`uses-cbgraph.sh`
finds `SystemCBGraph.eventuallyStable`). **It is not complete**: three lemmas of `Gaps.lean` are
still `sorry`; all three are facts about Java regular expressions on rendered AS paths:

1. `cls_prepend`: prepending an AS of the fabric (10 digits, `42…`) to a fabric path
   `F ++ 64500 :: asns` (F fabric ASes, `0 < asns < 4200000000`) keeps its class (for each of the 8
   `classRegex`).
2. `lists_by_class`: every AS-path access list of the configurations except `FABRIC-AS` gives on a
   fabric path of class `t` the same answer as on the sample path of class `t` (`EdgeChecks.sample`):
   the configurations' regexes (`_6461_`, `^[0-9 ]* 646[0-4][0-9]$`, `( 65400)+ 65400_`, …) agree
   with `classRegex` on fabric paths.
3. `fabricAs_false`: the list `FABRIC-AS` (`_42[0-9]{8}_`) does not match an AS path the WAN
   announces in order (`InOrder`: `64500 :: asns`, `asns < 4200000000`).

So `check.sh` will fail (sorry). Everything else is proved.

## Findings
- Simulation (concrete WAN paths, one per class, `Network.converge`): for every class 1..8 every
  router selects a route for the prefix. The theorem looks true: I compared every regex of the
  configurations with `classRegex` by hand on the paths of the fabric and found no disagreement.
- Every down link is closed to exactly one class (`Defs.linkClass`); up links refuse 65000:1 on the
  export side.

## Approach (all in this folder)
`PrefixProof` (CBGraph/Bgp) with interface `Pt p t i r` (`Defs.lean`): network p, BGP, routing,
65003:1 present, NO_EXPORT/NO_ADVERTISE absent, 65000:1 present below the cores, AS path =
(ASes of routers of upper tiers) ++ 64500 :: asns, `OfClass t`. CB-edges: the down links open to
class `t` (`edgeB`); reach from the cores to all edge routers in 2 steps by `native_decide`
(`reach_all`).

Modules:
- `Comm.lean`: membership in `CommunitySet.ofArray` (qsort is a permutation; core's private helpers
  are reached through their equation lemmas by name, `qsort_private%` — a term elaborator that only
  names a constant).
- `Ana.lean`, `AnaSound.lean`: abstract interpreter of the route maps (possible `Result`s given an
  oracle for atomic guards: AS-path lists, community lists, prefix lists), proved sound for
  `execAll/callPolicy/exec/eval` with `Std.Do` triples; frame: everything but local preference,
  metric, communities unchanged; communities = input ∪ some of K. `process_res`.
- `MustAna.lean`: flow-sensitive variant (each result carries a flag "the output carries C"),
  `msound`, `process_must`.
- `Xfer.lean`: export/import taken apart and put together; `xfer_facts`.
- `CommEval.lean`: community list `DOWN`; rejection lemmas; oracle `OD`.
- `Checks.lean`, `EdgeChecks.lean`, `MustChecks.lean`, `WanFacts.lean`: facts about the network by
  `native_decide` (all 112 policies in the fragment, every link's properties, every CB-edge accepts
  class-t routes, cores set 65000:1 / 65003:1, prefix list `FABRIC`, community list `INTERNAL`).
- `Links.lean`: the four conditions of `PrefixProof` (input_fits, link_fits, root_ok, edge_ok),
  proved from the above and `Gaps.lean`.
- `Solution.lean`: assembly.

## What remains
The three regex lemmas. A way to prove them: a relational semantics of `Regex` with soundness
(and, for the class regexes, completeness) of `Regex.ends`, a shift lemma for start-free regexes,
and then either per-regex arguments or a verified derivative/automaton check over the language of
rendered fabric paths. Not done for lack of time.

## Log
- 04:45 Comm, Ana, AnaSound done.
- 04:52 Defs, Solution skeleton (CB-graph conclusion) done.
- 05:00 Xfer, CommEval, Checks; link_fits proved modulo gaps.
- 05:08 edge_ok proved modulo gaps.
- 05:13 input_fits, root_ok proved modulo gaps.
- 05:37 MustAna (flow-sensitive analysis) done; core_down, wan_ext proved.
- 05:40 WanFacts (prefix list FABRIC, community list INTERNAL); wan_oracle_ok reduced to
  `fabricAs_false`.
- 05:43 final: build OK with 3 sorry (Gaps.lean); check.sh rejects (audit: sorry).
