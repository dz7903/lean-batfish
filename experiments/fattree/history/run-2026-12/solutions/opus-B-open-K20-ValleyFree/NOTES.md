# NOTES — FatTree.Open.K20.valley_free

- start: Tue Dec 22 04:02:32 UTC 2026
- 04:12 WAN-rejection lemma (`Reject.lean`) proved; block step with arbitrary WAN input (`BlockRej.lean`)
- 04:20 generic CB-graph proof (`Proof.lean`) compiles; the first edge check fails (edge0_0 exports
  from its BGP RIB, not its main RIB); Q and the edge check reworked
- 04:26 **done**: `lake build experiments.fattree.runs.trial.Solution` builds, and
  `./check.sh trial open 20 ValleyFree` passes (audit ok, comparator ok, CB-graph found:
  `SystemCBGraph.eventuallyStable`). Axioms: propext, Classical.choice, Quot.sound and one
  native_decide axiom.

## Status
Proved, no `sorry`. Nothing remains.

## Approach
The theorem follows from `SystemCBGraph.eventuallyStable` applied to `FatTree.Trial.cbGraph`
(`Proof.lean`), a `SystemCBGraph` of `network.system` under `Open network` with indices
`Idx = conn | dst`. The proof in `Proof.lean` works for any network `M` and menus `U` that pass
the Bool checks of `Data.lean`; `Solution.lean` evaluates all the checks at once with a single
`native_decide` (`checks`), which takes a few seconds.

- **Invariant** `Inv v X := KeepsBlock blk (U v) X`: the routes for the destination 10.0.0.0/24
  in v's main/BGP RIBs are among a finite menu `U v`. `U` is computed by a closure over the
  sessions (`Data.lean`, `theU`); it is not trusted, because the library's
  `Network.blockRouterCheck` checks that it is closed.
  Updates keep it (`g_inv`) by `step_block_rej` (`BlockRej.lean`). That is the library's
  `step_block` with one change: the library bounds what outside peers announce by a finite menu,
  but under `open` the WAN may announce anything. Instead, every external session's import
  policy must provably reject the destination (`importRejects`, proved in `Reject.lean`). The
  cores' `FROM-WAN` starts with `match prefix-list INTERNAL → return false`, and
  `process_rejects` shows by unfolding the interpreter that such a policy rejects every route
  for a prefix the list permits, whatever its other attributes. The library's analysis
  (`accepts_bound`) cannot express "everything but INTERNAL", so it could not be used here.
- **Valley-freeness** comes from the invariant: every route in `U i` for the destination is
  valley-free (`vfAllB`, decided by `valleyFreeB`, which is sound by `valleyFreeB_sound`).
- **Q v conn**: the main RIB is `mainRib rs` with the router's base routes in `rs`. A root for
  every router (`g_conn`), since every update builds it that way.
- **Q v dst**: v has a best path r for dst. For `edge0_0`, r is a routing route only if its
  admin distance is ≥ 1 (so it is not the connected route). For other routers, r is active in
  the main RIB.
  - Root at `edge0_0` (own `[conn]`, `g_origin`): it redistributes its connected /24 (in its old
    main RIB because of `conn`), so that route becomes a candidate (`bgpCandidates_originated`,
    `localBest_network` in `Steps.lean`), and `selectBgp_nonempty` picks something.
    `bgpCandidates_admin` shows the pick is not a routing route with distance 0.
  - Edges u → v (own `[conn]`, `g_edge`), along a tree: aggr0_i ← edge0_0; core c ←
    aggr0_(c/10); aggr p_i ← core 10i; edge p_x ← aggr p_0 (edge0_x ← aggr0_0). Whatever
    best path u holds is in `U u`. `edgeB` checks that its export (`exports_mem`, or
    `exports_mem_self` for edge0_0's self-originated routes, since edge0_0 exports from its BGP
    RIB) is imported by v with next hop = the session's peer. That next hop resolves through v's
    connected route (from `conn`), so the route is a candidate (`bgpCandidates_mem`) and v
    selects a dst route. That route is active: there is no multipath, every dst route in
    `U v` has the same (admin, metric), and v has no other dst route
    (`step_main_block`, `mem_mainRib_of_min`).
- Connectivity of every target `(v, dst)`: membership in `closure roots edges 8` (`connB`).

## Files
- `Reject.lean`: policies whose first statement rejects a prefix; `importRoute_rejects`.
- `BlockRej.lean`: copies of the library's `bgpCandidates_block` / `bgpStep_block` /
  `step_block`, where the external-input menu is replaced by `importRejects`.
- `Steps.lean`: generic update lemmas (`mem_mainRib_of_min`, `exports_mem_main`,
  `exports_mem_self`, `localBest_network`, `bgpCandidates_originated`).
- `Data.lean`: menus, CB-graph roots/edges, Bool checks.
- `Proof.lean`: the CB-graph and `valley_free_of_checks`.
- `Solution.lean`: the theorem.
