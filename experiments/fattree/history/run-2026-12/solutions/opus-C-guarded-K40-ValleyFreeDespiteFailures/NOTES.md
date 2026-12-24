# NOTES — guarded K40 valley_free_despite_failures

- start: Wed Dec 23 14:59:59 UTC 2026

## Approach
A `SystemCBGraph` of the network (`Final.graph`), concluded with
`SystemCBGraph.eventuallyStable_chains` (k = 19, 20 link-disjoint chains per target).

- **Interfaces** (`Defs.lean`): routers have roles by hostname (edge0_0; aggr of pod 0; cores;
  aggr of pods ≥ 1; other edges of pod 0; edges of pods ≥ 1). `P role r` constrains the routes
  for the destination 10.0.0.0/24: the AS-path rendering by a repetition-free regex (or a
  literal), the community 65000:1 (`DOWN`), no NO_ADVERTISE/NO_EXPORT, `isBgpRoute`,
  `nonRouting = false`. The invariant is `KeepsBlockP blk (PI v) ∧ AllFwd` (`Inv.lean`).
- **Link conditions by the solver** (`Keep.lean`, `Deliver.lean`): `link_classes` over all
  64020 directed links (+ main-RIB exports of edge0_0): 52 classes; and over the 32000
  delivering links (up from edge0_0 to the cores, down from them): 45 classes. All `crush`.
- **Origination of edge0_0** (`Origin.lean`): residual program of its redistribution policy
  (`resolvePolicy … = Torig`, checked by native_decide on the configuration), then
  `process_vc` + simp/crush on the residual.
- **Configuration facts** (`Facts.lean`): one Boolean check over all routers
  (native_decide; topology/configuration only).
- **CB-graph** (`Graph.lean`): predicates `0 = conn` (main RIB resolves the neighbors),
  `1 = orig` (edge0_0's connected route of the destination), `2 = sel` (selects a route for the
  destination that it exports: self-originated or active). Roots: conn everywhere, orig and
  sel (own [orig]) at edge0_0. Edges: sel over every delivering link, own [conn].
  Proofs from the update's structure (`Generic.lean`: step_shape, cand_of_link, sel_of_cand,
  cand_of_origin, localBest_nonempty, exports_mem').
- **Chains** (`Final.lean`): certificate built by walking back from each in-edge of the
  target (not trusted), checked by `chainsOk` with native_decide (~20 s).
- **Valley-free** (`VF.lean`, `Final.vf_role`): the language of each interface regex
  (`findCre`) is included (`Cre.incl`, native_decide) in tier patterns whose words are
  tries of the decimal strings of the ASes of each tier; a rendering in a pattern is a path of
  single ASes of those tiers (`segs_of_seq`), hence `pathTiers` is the pattern, up-then-down.

## Pitfalls met
- `link_classes` needs repetition-free regexes, and the unfolding list must include
  `Route.isBgpRoute/asPath/communities`, Option simp lemmas, `DOWN`, `Advertisable`.
- Elaborating `network.routers[i]` (concrete network) hits max recursion; everything is
  stated for a variable `M` with `hM : M = N`. Defeq checks `keepTable.links =?= keepLinks`
  also blow up: use `simp only [keepTable, …]` lemmas instead.
- A custom inductive index type made the chain search run in the interpreter (too slow):
  indices are `Nat`.

## Status
- Proved. `lake build experiments.fattree.runs.trial.Solution` succeeds, and
  `./check.sh trial guarded 40 ValleyFreeDespiteFailures` passes: audit ok, comparator
  accepts (axioms propext, Classical.choice, Quot.sound, Crush.crushSorry + native_decide),
  CB-graph found (`SystemCBGraph.eventuallyStable_chains`), solver used.
- Nothing remains. Note for review: edge0_0's origination VCs (`Origin.lean`) are about
  redistribution, not a BGP link; their residual goals close by `simp` (crush gets none).
Wed Dec 23 16:32:30 UTC 2026
Wed Dec 23 16:34:04 UTC 2026
