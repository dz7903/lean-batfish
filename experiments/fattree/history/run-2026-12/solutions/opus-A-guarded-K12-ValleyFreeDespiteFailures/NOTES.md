# VF, guarded, 12 pods — notes

`date` at start: Fri Dec 18 09:05:34 UTC 2026

## Approach

* **Safety (valley-free).** Block = the destination prefix. `Data.lean` computes, by a
  fixpoint, `U i`: the routes router `i` may ever hold for the destination
  (`LeanBatfishLib` `Blocks.lean`, `blockRouterCheck`). `KeepsBlock blk (U i)` is a per-router
  invariant (`run_invariant_adm` + `step_block`); every route of `U i` is valley-free (checked
  by `valleyCheck`).
* **Liveness.** Per-router invariants: KeepsBlock, BGP best paths are non-routing or have
  distance ≥ 20, and (for routers without a base route in the block) best paths in the block
  are active in the main RIB. After a router's first update its main RIB contains its base
  routes, so neighbor next hops resolve. `goodLink` checks that every route of `U k` that can
  be a best path is exported over the session and imported by the neighbor with a resolvable
  next hop. "Has a route for dst forever after some time" spreads along good, unfailed hops.
  For each edge router, `families` gives 6 link-disjoint families of paths from edge0_0;
  5 failed links cannot kill all 6 (pigeonhole over `optOf`).

## Status
- 09:2x: `Data.lean`/`Checks.lean`: U fixpoint and all checks pass by `native_decide`
  (`allChecks_ok`).
- `Runs.lean` (generic run lemmas), `Select.lean`, `State.lean` (invariant `Inv` kept by every
  update), `Spread.lean` (`hop_update`, `e_update`): proved, no sorry.
- Remaining: run-level assembly (invariant at all times, eventual Q0, hop propagation, path
  families + pigeonhole, final theorem) in `Solution.lean`.
- 09:23 (`date`: Fri Dec 18 09:23:55 UTC 2026): **done.** `Live.lean` (invariant at all
  times, eventual Q0, `e_live`, `hop_live`), `Edges.lean` (`chain_live`, `edge_live` with the
  pigeonhole over the six path families), `Solution.lean` (final theorem).
  `./check.sh trial guarded 12 ValleyFreeDespiteFailures` → "Your solution is okay!".
  Nothing remains.

## Files
`Data.lean` (computed U, checks), `Checks.lean` (`allChecks_ok` by `native_decide`),
`Runs.lean`, `Select.lean`, `State.lean`, `Spread.lean`, `Live.lean`, `Edges.lean`,
`Solution.lean`.

## Pitfall
With the concrete `network`, writing `network.routers[i]` (or `xs[i]'h`) makes the bound
tactic unfold the model and hit max recursion; state lemmas over a variable `N`, use
`xs[i]'(by exact h)`, and keep hypotheses such as `E < N.size` out of the context.
