# Notes: FatTree.Paths.K20.external_route

- Tue Dec 29 19:05 UTC 2026: start.

## Approach
`ReachSpec` (`LeanBatfishLib/Smt/Reach`) with cases = the 8 classes, interfaces by (tier, class):
external tag, DOWN tag (aggr/edge) or not (core), OfClass as 8 literal regexes on the rendering,
AS-path shape as `Re` (core: `64500 <non-fabric>*`; aggr: core AS then that; edge: aggr AS then that).
`delivers`: down links that carry a sample route of the class (computed by evaluation; checked by
the solver). Conditions by one `link_classes`; conclusion by `ReachSpec.eventuallyStable`.
Developed first on k4 (`K4Dev.lean`, scratch).

## Files
- `Defs.lean`: interfaces `I` (tier, class), `M`, `ClassOk` (8 literal regexes = `classRegex`), path
  languages `wanPath`/`corePath`/`aggrPath`, `delivers` from sample routes (`held`, `downLinks`), `spec`, `table`.
- `Links.lean`: `link_classes table_ok` (all link and import conditions, by the solver).
- `Main.lean`: `main`: from `table_ok` to the theorem via `ReachSpec.eventuallyStable`; the setting gives `M`
  (`hadm`), the interfaces give the requirement (`hφ`). Structural facts by `native_decide`
  (netOk, reachOk = CB-graph connectivity, baseIn, which routers are cores/edges, regex parsing).
- `Solution.lean`: `external_route := Sol.main Sol.table_ok ...`.

## Log
- 19:40 The whole pipeline works on k4 (scratch copy K4*.lean): link_classes 544 classes in 2.5 min, all
  proved; axioms propext, Classical.choice, Quot.sound, Crush.crushSorry (+ native_decide).
  First attempt failed only on the WAN imports: the prefix condition must be stated as 4 literal
  `containsPrefix` facts (not `∀ q ∈ fabricBlocks`) so that `prefix_bits` sees it.
- 19:43 `Main.lean` (k20) builds (needs `attribute [local irreducible] tierOf` so that the unifier
  does not evaluate the network). k20 `Links.lean` started: 64800 link labels, 1888 classes.
- 20:14 k20 `Links.lean`: all 1888 classes proved (30 min wall, `lake build`). `Solution.lean` builds.
  K4 scratch files removed. Running `./check.sh trial paths 20 ExternalRoute`.
- 20:20 **Done.** `./check.sh trial paths 20 ExternalRoute` passes (exit 0): comparator accepts, the
  CB-graph is found (`external_route → Sol.main → ReachSpec.eventuallyStable →
  PrefixProof.eventuallyStable → SystemCBGraph.eventuallyStable`), axioms include `Crush.crushSorry`.
  Nothing remains. Note: a clean build of `Links.lean` takes ~30 min (16 cores).
