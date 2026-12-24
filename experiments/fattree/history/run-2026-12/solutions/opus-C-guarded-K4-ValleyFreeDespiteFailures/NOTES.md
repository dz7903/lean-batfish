# NOTES — guarded K4 `valley_free_despite_failures`

- Start: Thu Dec 10 01:29 UTC 2026
- Done:  Thu Dec 10 01:59 UTC 2026 — `./check.sh trial guarded 4 ValleyFreeDespiteFailures`
  passes (audit ok, comparator ok, CB-graph `eventuallyStable_chains`, uses `Crush.crushSorry`).

## Status
**Proved, no sorry.** All steps below are proved.

## Approach
A `SystemCBGraph` of `network.system` (`Solution.lean`, `Proof.graph`), with its conclusion from
`SystemCBGraph.eventuallyStable_chains` (k = 1; failed links `bothWays F` are, up to direction,
the at most 1 link of `F`).

- **Interfaces** (`Interfaces.lean`): one symbolic predicate per role (`P`): AS-path rendering
  equal to one of a few literal strings, communities (`65000:1`, no-advertise, no-export),
  flags (`generated`, `nonRouting`, `receivedFrom`). `Pk` splits `edge0_0`'s interface into its
  BGP routes and its connected route (main-RIB links).
- **Invariant** (`Inv.lean`): `Inv v X := KeepsBlockP block (Pi v) X ∧ AllFwd X`, kept by
  `step_blockP` (+ `step_fwd`). Link conditions: `link_classes keepOk : keepTable` (66 links,
  `KeepLinks.lean`, with `smt.classes.ids false`; with identifier abstraction the
  aggr→edge classes time out). Origination at `edge0_0`: `route_vc` + `crush` (`Orig.lean`).
- **Converged predicates** (`CB.lean`): `conn` (neighbors' next hops resolve in the main RIB),
  `orig` (edge0_0's main RIB has its connected dst route), `sel` (selects a dst route within
  `Pk _ false`, active in main or self-originated). Roots: `conn` everywhere, `orig` and `sel`
  at edge0_0; edges: `sel → sel` over 32 links of `cbLinks` (up from edge0_0 to the cores, down
  to all edge routers), with `own = [conn]`. Delivery on each edge link:
  `link_classes deliverOk : deliverTable` (`DeliverLinks.lean`).
- **Fault tolerance**: two link-disjoint chains per edge router (`findChains`, checked by
  `chainsOk` with `native_decide`).
- **Valley-free** (`PathInv.lean`, `Valley.lean`): a rendering equal to a literal list of ASes
  gives the AS path (`render_eq_list`, via `List.splitOn_intercalate`); the tiers of these
  literal paths are checked on the topology by `native_decide` (`paths_vf`).
- `Facts.lean`: topology/configuration literals by `native_decide`; router configs equal the
  snapshot's by the Bridge (`config_eq_of_hostname`).
- `Gen.lean`: small facts on one update (export of self-originated best paths, `localBest`
  keeps a route per network, one best path per prefix, ...).
