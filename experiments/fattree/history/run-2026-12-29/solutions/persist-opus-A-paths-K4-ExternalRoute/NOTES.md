# NOTES — FatTree.Paths.K4.external_route

## Status
**Proved.** `./check.sh trial paths 4 ExternalRoute` passes (audit ok; comparator: "Your solution is
okay!"). No `sorry`, no axioms beyond propext / Quot.sound / Classical.choice and native_decide's.

## Timeline
- Tue Dec 29 11:02 UTC 2026: start.
- ~11:15: simulation (scratch, /tmp/sim) for one path per class: every edge router gets a route
  for every class; the theorem looks true.
- 11:26: Rx.lean (regex semantics + automaton checker) done.
- 11:45: Comm.lean, Pol.lean (route-map semantics) done.
- 11:58: Xfer.lean, RxPath.lean done.
- 12:00: Net.lean: `netSafe` and `netLive t` (t = 1..8) evaluate to true.
- 12:12: Safe.lean (`step_safe`), Pfx.lean, Facts.lean done.
- 12:15: Live.lean (`live_core`, `live_link`) done.
- 12:17: Dyn.lean, Main.lean, Solution.lean; check.sh passes.

## Approach
Safety invariant (per router, all times, `run_invariant_adm`), `Safe.lean`:
every route for p in main/bgp/bgpBest satisfies `GoodR p t tier r`: BGP route, carries 65003:1
(externalTag), no NO_EXPORT/NO_ADVERTISE, 65000:1 below the cores, and AS path `F ++ W` where
W = 64500 :: asns is the WAN path (ASNs < 4.2e9, class t only) and F has (2 - tier) ASes of
cores/aggregation routers. Routes going up a link are rejected (65000:1 is denied), routes going
down keep the invariant, routes from the WAN get it at the core (FROM-WAN adds 65003:1).
`OfClass t` of `F ++ W` follows from that of `W` (`class_transfer`).

Liveness (`Live.lean`, `Main.lean`): fairness. After its first update a router resolves its
neighbors' addresses (connected routes, `Res`). A core that updates reading its own resolved
state takes the WAN route (`live_core`). A router updating on a live link (a link whose export and
import route maps accept every good route of class t), reading a neighbor that has a route, gets
one (`live_link`). `netLive t` checks that every edge has an aggregation router and a core joined by
live links; `ev_of_updates`/`reads_after` turn this into "eventually forever".

Pieces:
- `Rx.lean`: relational semantics `Run` of `Regex.ends` (sound for all regexes, complete for
  the class regexes), a stack-NFA in find mode, a product exploration with a DFA language of
  rendered AS paths, checked by `check` (proved sound: `check_sound`).
  Private helpers of `Regex.ends` are reached through its equation lemmas (`priv_all`).
- `RxPath.lean`: decimal digits of AS numbers, DFAs `AF` (fabric ASes), `AW` (WAN paths), the regex
  oracle `RO` and `class_transfer`.
- `Comm.lean`: membership in `CommunitySet.ofArray` (a copy of `Array.qsort`, equal to it by
  `with_unfolding_all rfl`).
- `Pol.lean`: route maps as decision trees: `exec_rm`, `process_import`, `process_export`,
  abstract evaluation with partial knowledge of guards (`absRM_sound`, `Kof_sound`).
- `Xfer.lean`: `exportRoute`/`importRoute` through route maps (`export_facts`, `import_facts`,
  `export_accept`, `import_accept`).
- `Net.lean`, `Facts.lean`: checks computed on the network (native_decide; `liveOK_true` ~15 s).
- `Pfx.lean`: the FABRIC prefix lists do not match external prefixes.
- `Dyn.lean`: fair-schedule lemmas.
