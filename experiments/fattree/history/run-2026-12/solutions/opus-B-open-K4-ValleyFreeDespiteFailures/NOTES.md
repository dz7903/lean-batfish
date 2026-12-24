# NOTES — FatTree.Open.K4.valley_free_despite_failures

Started: Thu Dec 10 07:14 UTC 2026. **Status: proved; `./check.sh trial open 4
ValleyFreeDespiteFailures` passes** (comparator OK, CB-graph found:
`SystemCBGraph.eventuallyStable_chains`).

## Approach
A `SystemCBGraph` on `network.system` (`Proof.lean`, `FatTree.Trial.G`), with the conclusion
from `SystemCBGraph.eventuallyStable_chains` (k = 1 failed link, two link-disjoint chains per
edge router, certificate from `findChains`, checked by `chainsOk` via `native_decide`).

- **Invariant** `Inv v x := KeepsBlock (· == dst) (U v) x`: every route for the destination in a
  router's tables is one of a finite list `U v` (`Checks.lean`), computed as a closure of
  export/import and checked closed by `Network.blockRouterCheck` (native_decide).
  The library's `step_block` needs finite menus for WAN input, which `Open` does not give
  (the WAN may announce dst with any attributes). `Block.lean` copies `bgpCandidates_block`,
  `bgpStep_block`, `step_block` with the menu hypothesis replaced by "every in-block route from
  a peer outside is rejected on import". `Reject.lean` proves that: the cores' `FROM-WAN` first
  clause matches prefix-list INTERNAL (contains 10.0.0.0/24) and returns false
  (`process_rejects`, `importRoute_rejects`, by evaluating the interpreter on a symbolic route).
- **Valley-freeness**: every route of `U v` for dst is valley-free (`valleyB`, native_decide) —
  gives the second half of the requirement from the invariant alone.
- **Converged predicates** (`Idx`): `conn` (main RIB is a `mainRib` and holds the connected
  routes of admin 0 / metric 0), `dst` (bgpBest has a dst route, not a connected route, that the
  router exports: originated by itself, or active in the main RIB).
- **Roots**: `conn` at every router (no own predicates); `dst` at edge0_0 with own `[conn]`:
  the connected 10.0.0.0/24 is redistributed (network statement), reaches the candidates
  (`bgpCandidates_orig`, `localBest_network` in `Lemmas.lean`), and self-originated routes beat
  any other dst candidate (`selectBgp_dominant`, checked with `prefCmp`).
- **Edges** (32): over each BGP link (u → v) where every route of `U u` for dst (except
  connected) is exported, imported and its next hop resolves on a connected route of v
  (`edgeOkB`), and v's main RIB has no other dst routes than BGP routes of one key (`activeB`),
  so the selected best path is active and exported on (`exports_mem'`).

## Files
- `Reject.lean` — FROM-WAN rejects dst. `Block.lean` — block lemmas with WAN rejection.
- `Lemmas.lean` — generic lemmas on one update. `Checks.lean` — computed `U`, checks, roots,
  edges, targets, chain certificates. `Proof.lean` — VCs, the CB-graph, `main`.
- `Solution.lean` — the theorem, `:= FatTree.Trial.main F hF hk`.

## Log
- 07:20 reject lemma for FROM-WAN proved (Reject.lean)
- ~07:24 all computed checks pass; Block.lean compiles
- ~07:27 Lemmas.lean done; Proof.lean roots/edges VCs
- 07:30 Solution builds; check.sh passes (comparator + uses-cbgraph)
