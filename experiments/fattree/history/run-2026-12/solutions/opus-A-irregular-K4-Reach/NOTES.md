# NOTES — FatTree.Irregular.K4.reach

start: Thu Dec 10 08:38:55 UTC 2026
done (check.sh passes, "Your solution is okay!"): Thu Dec 10 08:51 UTC 2026

## Status
**Proved**, no sorry, no axioms beyond propext/Quot.sound/Classical.choice and native_decide.
`./check.sh trial irregular 4 Reach` passes.

## Files
- `Checks.lean`: computed data and `native_decide` facts.
  - `U i`: the routes router `i` may hold for dst = 10.0.0.0/24, by closure (`iterU`, 8 rounds;
    stable after 6). `blockCheck_ok`: every router passes `Network.blockRouterCheck` for the
    block `(· == dst)` with `U` (so `U` really is closed).
  - spanning tree `parent`/`depth` rooted at edge0_0 (index 12); `edgeCheck p i`: on the session
    from `p` to `i`, every dst route in `U p` (at the root: its self-originated BGP routes) is
    exported, imported, has dst as network and a next hop resolving via a connected route of `i`.
  - `stepCheck_ok` (updates never fail), indices, no OSPF/IS-IS, no multipath, root facts
    (no announcements/aggregates, the connected 10.0.0.0/24 is redistributed into BGP).
- `Dyn.lean`: generic run lemmas: `stick`, `eventually_of_step` (fairness: if all reads
  eventually satisfy R and an update reading R-states gives Q, then eventually always Q),
  `eventually_all`.
- `Local.lean`: generic helpers (`mem_mainRib_zero`, `exports_mem'` with the
  export-from-BGP-RIB keep condition, `localBest_network`, protocol lemmas) and network facts:
  `keeps_run` (block invariant at all times, via `step_block` + `run_invariant_adm`),
  `base_update` (after an update the main RIB holds the connected routes), `resolvedIn_of`.
- `Step.lean`: `root_good` (edge0_0's update selects a BGP route for dst) and `step_good`
  (a non-root router whose parent is Good and whose main RIB has connected routes selects a dst
  route that is active in its main RIB, so it exports it in turn).
- `Solution.lean`: assembly by strong induction on depth + `eventually_of_step`.
