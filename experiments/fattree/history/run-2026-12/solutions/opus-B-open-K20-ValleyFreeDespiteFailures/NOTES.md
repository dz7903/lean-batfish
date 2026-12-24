# VF, open, k=20 — notes

start: Tue Dec 22 06:48:41 UTC 2026

## Approach
- **Block invariant.** Block = {dst}. `Inv v x := KeepsBlock blk (U v) x ∧ AllFwd x`, where
  `U v` (routes router v may hold for dst) comes from an untrusted semi-naive fixpoint
  (`Data.lean`, 42202 routes) and is checked by the library's `blockRouterCheck` with empty
  menus; preservation is the library's `step_block` / `step_fwd` (`Graph.lean: update_inv`).
- **Open input.** The WAN import policy `FROM-WAN` first rejects `INTERNAL` (10/8 ...), so an
  announcement for dst from outside imports nothing (`Reject.lean: importRoute_rejectFirst`, a
  small symbolic lemma about the interpreter on a policy of that shape, the shape being checked
  by computation). An update with input x equals the update with x minus dst routes
  (`Input.lean: step_filter`), which satisfies the empty menu.
- **CB-graph** (`Graph.lean: graph`, a `SystemCBGraph`). Indices `conn` (main RIB resolves each
  BGP neighbor's address; at edge0_0 also holds a routing route for dst) and `sel` (bgpBest
  has a route for dst that is not a distance-0 routing route). Roots: `conn` at every router
  (own = []); `sel` at edge0_0 (own = [conn]: it redistributes its connected route). Edges:
  sel(u) → sel(v) (own = [conn]) over every session on which every route of `U u` is exported
  and imported with the neighbor's address as next hop (`sendsAllB`, 4000 edges). Sessions
  advertise inactive routes, so no main-RIB activeness is needed. Distance-0 routes are
  excluded from `sel` via the library's `bgpCandidates_admin`.
- **Failures.** `SystemCBGraph.eventuallyStable_chains` with k = 9: every edge router's `sel`
  ends 10 pairwise link-disjoint chains (`findChains` + `chainsOk`, checked).
- **Valley-free.** Every route of `U i` for dst is valley-free (`valleyFreeB`, checked).
- All computation is one `native_decide` (`Checked.lean: allChecks Utable = true`, ~2 min), so
  the table is computed once.

## Progress
- 07:27 Reject, Input, Lemmas proved; all checks evaluate to true.
- 07:34 Graph.lean complete (invariant, roots, edges, requirement); Solution.lean type-checks
  with the check stubbed; building the native_decide module.
- 07:45 DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds; `./check.sh trial
  open 20 ValleyFreeDespiteFailures`: audit ok, comparator "Your solution is okay!", CB-graph
  found (`SystemCBGraph.eventuallyStable_chains`). Axioms: propext, Classical.choice,
  Quot.sound and the one native_decide axiom of `VF.allChecks_true` (~33 s to build).

## What remains
Nothing for this theorem.

## Files
- `Reject.lean`: a policy starting with "if match prefix-list then return false" rejects; BGP
  import through it yields nothing.
- `Input.lean`: the update ignores input routes whose import yields nothing.
- `Lemmas.lean`: valley-free check soundness, `localBest` keeps networks, originated routes give
  candidates, exports on advertise-inactive sessions.
- `Data.lean`: U fixpoint, CB roots/edges, targets, all checks (as one Bool on a table).
- `Checked.lean`: `allChecks Utable = true` by `native_decide`.
- `Graph.lean`: invariant, predicates, VCs, the `SystemCBGraph`, requirement from Q/Inv.
- `Solution.lean`: the theorem via `eventuallyStable_chains` (k = 9, F₀ = F).
