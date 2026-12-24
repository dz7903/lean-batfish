# NOTES — FatTree.Plain.K12.reach

## Status: PROVED
`./check.sh trial plain 12 Reach` passes: audit ok, comparator accepts the solution
(axioms: propext, Quot.sound, Classical.choice, native_decide aux axioms), and
`uses-cbgraph.sh` finds `SystemCBGraph.eventuallyStable`.

## Approach
A CB-graph `G : SystemCBGraph network.system (Quiet network) Bool {}` (Solution.lean).
The conclusion comes from `SystemCBGraph.eventuallyStable`, with every router's `true`
predicate as a target.
- `dist v`: BFS hop distance from edge0_0 (index 108) over the BGP sessions. `asDist a`: the same,
  indexed by AS number (Facts.lean, computed).
- `Inv v x`: `AllFwd x` (library `step_fwd`), and every route for 10.0.0.0/24 in bgpBest/main is
  `OK`. At edge0_0 that means r0 (its connected route) or y0 (r0 redistributed). Elsewhere it means
  a learned eBGP route (weight 0, lp 100, protocol bgp, no communities) whose AS path is
  distance-consistent (`GoodPath`: |P| ≥ dist v, and the j-th AS has asDist + j + 1 ≤ |P|).
- `Q v false` = `QConn`: every session's next hop resolves in main (via the connected /31), and
  r0 ∈ main at edge0_0. A CB-root for every router (`conn_update`).
- `Q v true` = `QReach`: some dst route is selected, and every selected dst route has
  |AS path| ≤ dist v. There is a root at edge0_0 (own [conn], `reach_root`). There is an edge
  over each session from a neighbor u with dist u + 1 = dist v (own [conn], `reach_edge`).
  Dominance (`selectBgp_dominant`) works because all learned candidates tie on weight, local
  preference and protocol, so the shorter AS path wins.
- Connectivity: `closure roots edges 10` contains every (v, true), checked by native_decide.

## Files
- Lemmas.lean: generic semantic lemmas. They cover the shape of the generated peer export
  policy (`process_peerExport`), export and import (`Exported`, `Imported`), `exports_from`,
  `exports_mem'` (advertise-inactive), `localBest_network`, and `bgpCandidates_from'`.
- Facts.lean: network-specific definitions and facts checked by native_decide (router and
  session checks, r0/y0).
- Graph.lean: GoodPath, OK, Inv, and the unpacked facts.
- Main.lean: `cands_spec` (every dst candidate), `inv_update`, `conn_update`, `reach_root`,
  `reach_edge`.
- Solution.lean: the CB-graph and the theorem.

## Log
- 12:54 start
- 13:03 plan fixed; export-policy lemma proved
- 13:08 generic lemmas proved
- 13:17 cands_spec and inv_update proved
- 13:21 roots and edges proved; graph assembled
- 13:22 check.sh passes
