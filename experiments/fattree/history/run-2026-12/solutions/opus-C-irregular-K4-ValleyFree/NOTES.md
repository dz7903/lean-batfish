# NOTES — FatTree.Irregular.K4.valley_free

**Status: proved.** `./check.sh trial irregular 4 ValleyFree` passes (audit ok, comparator ok,
CB-graph found: `SystemCBGraph.eventuallyStable`; axioms include `Crush.crushSorry`).

## Approach

Block = the destination `10.0.0.0/24` (`blk`). Routers numbered as in `network`:
`aggr<p>_<i>` = 2p+i, `core<c>` = 8+c, `edge<p>_<x>` = 12+2p+x (`edge0_0` = 12).

1. **Symbolic interfaces** (`Interfaces.lean`). `Body i a`: predicate on the BGP attributes:
   the AS-path rendering is one of the paths the policies allow up to router `i` (written as
   literal renderings), plus the `DOWN` community (`65000:1`) where it matters, and
   `receivedFrom = self` at `edge0_0`. `IfaceB i r`: a BGP route (`generated = false`,
   `nonRouting = false` except at `edge0_0`, no `NO_ADVERTISE`/`NO_EXPORT`) whose attributes
   satisfy `Body i`. `Iface i r := IfaceB i r ∨ (i = 12 ∧ connected route without BGP attributes)`.
   Invariant: `KeepsBlockP blk (Iface i)`.
2. **Solver verification conditions** (`Tables.lean`):
   - `keepTable` / `keepOk` (`link_classes`, 64 links): every session carries `IfaceB sender`
     into `IfaceB receiver` (or nothing); for sessions from `edge0_0` also the export of its
     connected route from the main RIB (`transferMain`).
   - `liveTable` / `liveOk` (`link_classes`, 19 links of `tree`): a route of `IfaceB sender`
     gets through, with the sender's address as next hop.
   - `redist_keeps`, `redist_live` (`route_vc`): `edge0_0`'s redistribution of its connected
     route gives a route of `IfaceB 12`, and gives one.
3. **Invariant** (`Keep.lean`): `BlockRouterP` for every router (conditions from the tables
   and configuration facts) → `step_blockP` → `inv_update`.
4. **CB-graph** (`Graph.lean`, `Assemble.lean`), `SystemCBGraph` with `I = Idx`:
   - `Q v conn`: main RIB resolves every BGP neighbor address (root at every router: connected
     /31 routes have preference (0,0), so they are in the main RIB).
   - `Q 12 orig`: main RIB holds the connected route for the destination (root).
   - `Q v best`: some best path for the destination, of `IfaceB v`, that `v` sends (active in
     the main RIB, or originated at `edge0_0`). Root at 12 with own `[orig]`
     (`cands_orig`, `localBest_has`); edges along `tree` with own `[conn]` (`edge_best`:
     `exports_mem'`, `liveOk`, `bgpCandidates_mem`, `selectBgp_nonempty`, `step_main_blockP`).
   - Connectivity of every router's `best` by `connected` (native_decide).
   - Conclusion: `cbGraph.eventuallyStable` with targets = every router's `best`.
5. **Valley-free** (`Decode.lean`, `Assemble.lean`): a rendering of decimal ASes separated by
   spaces determines the AS path (`path_eq_of_render`, via `String.toList_split_intercalate`
   and `Nat.repr_inj`); each literal rendering of each interface is checked valley-free at its
   router by computation on strings and the topology only (`lits_vf`, `vfCheckS`). A selected
   route is in the BGP best paths, so in `Iface i` by the invariant, so its rendering is one of
   the literals (`body_lits`).

`decide`/`native_decide` are used only on topology/configuration facts (`Facts.lean`: indices,
sessions, processes, base/connected routes of the configuration, hostnames), CB-graph
connectivity, and the string/topology valley-free check of literal renderings.

## Log
- 2026-12-10 10:07 start.
- 10:23 Interfaces.lean (symbolic interfaces), Decode.lean (render -> AS path decoding,
  valley-free check), Tables.lean (link_classes for keep + live tables, redistribution VCs by
  route_vc) build.
- 10:27 Facts.lean (native_decide facts on topology/config), Keep.lean (invariant kept by
  every update, via step_blockP + keepOk + redist_keeps) build.
- 10:31 LiveLemmas.lean + Graph.lean: predicates Q (conn/orig/best), roots and edge lemma proved.
- 10:33 Assemble.lean + Solution.lean: theorem proved; check.sh passes.
- 10:35 tidied Interfaces.lean; check.sh passes again.

## What remains
Nothing for this challenge.
