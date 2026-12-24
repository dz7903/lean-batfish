# NOTES — FatTree.Open.K20.valley_free_despite_failures

start: Tue Dec 22 07:48:14 UTC 2026

## Status: PROVED
`./check.sh trial open 20 ValleyFreeDespiteFailures` → "Your solution is okay!" (audit ok).
Axioms: propext, Classical.choice, Quot.sound, and one `native_decide` axiom (`allChecks_ok`).
finished: Tue Dec 22 08:23 UTC 2026

## Approach
- **Safety (valley-free, at every time).** Per-router invariant `Inv` (`Proof.lean`): the routes
  a router holds for dst (10.0.0.0/24) are among a computed finite set `U i` (`Compute.lean`,
  `Ucomp`, 42202 routes), and its best paths have BGP protocols. Preservation uses the library's
  block machinery, re-proved in `OpenBlock.lean` (`step_blockO`) so that the WAN input is
  handled by a hypothesis on imports instead of finite menus. The WAN cannot inject dst:
  the cores' `FROM-WAN` starts with "deny prefix-list INTERNAL" (`Wan.lean`,
  `importRoute_rejects`, by unfolding the policy interpreter). Every dst route of `U i` is
  valley-free (checked: `cVF`).
- **Liveness (edges select a dst route eventually).**
  - `edge0_0` originates dst after each update once it reads its own post-update state
    (`has_e00`: connected route kept in main RIB → `network` statement → best path).
  - Over a link u→v checked by `linkOKB` (every dst BGP route of `U u` is exported, imported,
    and its next hop resolves via a connected base route of v), if u eventually always has a
    sendable best path, so does v (`has_update`, `spread`), using fairness on non-failed links,
    liveness of v, and v's fresh reads of itself (no self-sessions).
  - Each edge router has 10 link-disjoint checked paths from `edge0_0` (`pathsOf`, `cPaths`):
    via aggr0_g, core 10g, aggr p_g (or via aggr0_g in pod 0). With ≤ 9 failed links, one is
    untouched (`Paths.lean`, `pigeon`).
- Generic lemmas: `Live.lean` (one update: spreading, origination, main-RIB facts, protocols),
  `Sched.lean` (eventually-from-active-updates, finite conjunction).
- All model facts are Boolean checks gathered in `allChecks` (`Checks.lean`) and proved by
  one `native_decide` (computes `Ucomp` once).

## Files
Compute.lean, Checks.lean, Wan.lean, OpenBlock.lean, Live.lean, Sched.lean, Paths.lean,
Proof.lean, Solution.lean.
