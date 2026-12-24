# Notes: FatTree.Guarded.K20.valley_free

Started 2026-12-21 19:16 UTC. **Status: proved; `./check.sh trial guarded 20 ValleyFree` passes**
(comparator accepts, CB-graph found: `SystemCBGraph.eventuallyStable`, axioms include
`Crush.crushSorry`). Finished Mon Dec 21 20:13:35 UTC 2026.

## Approach

- **Roles** (`Iface.lean`): routers are sorted by hostname into e00 (edge0_0), a0 (aggr0_*),
  c (cores), ap (aggr<p>_*, p≠0), e0 (edge0_*, x≠0), ep (edge<p>_*, p≠0).
- **Interfaces** (`PB`/`PR`): predicates on attributes: AS-path rendering found by a
  repetition-free regex (`reA0`, `reC`, `reAp`, `reEp`; empty path at edge0_0), the
  community 65000:1 (DOWN), NO_ADVERTISE/NO_EXPORT absent, admin 20 / metric 0 /
  nonRouting false, receivedFrom self at edge0_0; edge0_0 also holds its connected route (`PN`).
  Invariant: `KeepsBlockP` with block = dst (`Inv`).
- **Solver** (`Links.lean`): `link_classes` proves, for all 8010 link conditions (keep: the
  transfer keeps the receiver's interface, incl. main-RIB export from edge0_0) and 4000
  delivering conditions (the transfer delivers a route with the sender as next hop) along the
  CB-edges. `Redist.lean`: `route_vc` for edge0_0's redistribution (keeps / delivers).
- **CB-graph** (`Graph.lean`, `CB.lean`): `SystemCBGraph` with indices `base` (connected routes in
  a mainRib-built main RIB; root at every router) and `sel` (selects a BGP route for dst that it
  exports: own, or active in main). Root: edge0_0 `sel` from own `base`. Edges: along links where
  `delivers` (e00→a0, a0→c, a0→e0, c→ap, ap→ep), own `[base]`. Connectivity proved from
  `parentsOk` (native_decide: every non-origin router has a delivering neighbor) by induction on the
  role depth (connectivity only; stability comes from `SystemCBGraph.eventuallyStable`).
- **Valley-free** (`Paths.lean`, `VFCheck.lean`, `VF.lean`): a rendering found by an anchored
  repetition-free regex is one of the regex's finite words (via `find_iff_jmatch`); a rendering
  that parses as decimal ASNs separated by spaces determines the path; each word of each role's
  regex is checked by native_decide to parse into a path whose tiers (`tierOfAs`) followed by the
  role's tier climb then descend (fact about regex languages and topology only).

## native_decide uses (structure only)
`routerFacts_all` (indices, routerOkB, no OSPF/IS-IS, sessions' settings, base/connected routes
resolving next hops, config bridge by hostname), `e00Facts_ok`, `parentsOk_ok`, `size_eq`,
`roleOk_all` (regex words × tiers), `tier_roleOf`, `reE00_empty`, and link_classes' coverage check.

## Log
- 19:30 link_classes works on a first table.
- 19:35 Paths/VF (interface → ValleyFree) proved.
- 19:47 keep/del VCs mostly proved; fixes: unfold DOWN, NoStop, render="" at edge0_0.
- 20:00 Inv (BlockRouterP) proved; 20:05–20:11 Graph (inv_update, root_base, edge_sel, root_sel), CB.
- 20:12 Solution builds; check.sh passes.
