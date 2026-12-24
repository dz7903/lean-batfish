# NOTES — FatTree.Plain.K20.reach

date: Sat Dec 19 05:12 UTC 2026 — start

## Approach

A converges-before graph (`SystemCBGraph`, `Graph.lean`) of the network, concluded with
`SystemCBGraph.eventuallyStable`; symbolic interfaces kept by `KeepsBlockP`; the conditions on
the routes BGP links carry proved by the SMT solver with `link_classes`.

- **Block**: the destination prefix 10.0.0.0/24 (`block`).
- **Roles** (`Defs.lean`, from the hostname): `e00` (edge0_0, distance 0), `aggr0` (1),
  `edge0` and `core` (2), `aggrP` (3), `edgeP` (4).
- **Interfaces** `P role` (predicates on attributes): a learned route (`Learned`: protocol bgp,
  admin 20, MED 0, routing, not generated, weight 0, local preference 100, learned, its AS path
  has 4200000200 — kept opaque as `Orig` with rewrite rules `orig_eq`/`orig_prepend` — no
  no-advertise/no-export), AS-path length ≥ the role's distance, and when equal the rendering
  matches the role's regex of shortest paths. At edge0_0 (`POrigin`): its connected route, or its
  own route (received from self, empty path).
- **Converged shape** `Conv role`: the same with length = distance and the rendering in the
  regex; at edge0_0, its own BGP route.
- **Invariant** `Inv v x = KeepsBlockP block (P (role v)) x ∧ AllFwd x` (`Proof.lean`), kept by
  every update (`inv_update`, via `step_blockP` and `step_fwd`).
- **Predicates** (`CB.lean`): `conn` (each session's next hop resolves in the main RIB; edge0_0's
  main RIB has its connected route), `sel` (a best path for the destination of the converged
  shape that the router advertises — active in its main RIB, or its own; and every route for the
  destination in its main RIB and best paths of the converged shape).
- **Roots**: `conn` of every router (`conn_update`); `sel` of edge0_0 from its own `conn`
  (`sel_root`: its redistributed route is a candidate; every candidate is its own route).
  **Edges**: `sel` of a router from `sel` of its parent (a neighbor one hop closer) and its own
  `conn` (`sel_edge`: the parent's selected route is exported and imported as a route of the
  converged shape — deliver condition; candidates received from the parent are all of that
  shape; a route of the converged shape beats every other route of the interface —
  `Dominates`, `dominates_vc` in `Dom.lean`; the main RIB holds only the best paths for the
  destination).
- **Link conditions** (`Defs.lean`, `table`): for every BGP link a `keep` condition (interface
  of the sender → interface of the receiver, received from the sender's address), for links one
  hop closer a `deliver` condition (converged shape → some route of the receiver's converged
  shape; the label carries the receiver's AS so its loop check is against a literal), and for
  links from edge0_0 a main-RIB `keepMain` condition. All proved by `link_classes` (`V20.lean`:
  12010 conditions in 510 classes, ~2.5 min).
- edge0_0's redistribution (`OrigOk`, `OrigLive`) by `route_vc_prepare` (+ `crush`) on its
  literal redistribution policy (`I20.lean`).
- Computed checks (`native_decide`): structure of the routers (`structOk`, `connStructOk`:
  no OSPF/IS-IS, nothing else in the block, next hops in connected subnets, distinct session
  addresses), hostnames (`hostsB`), edge0_0's index and policy names, CB-graph connectivity
  (`connB`, closure of the roots and edges).

## Files

- `Defs.lean` roles, interfaces, converged shapes, labels, the table of links.
- `Proof.lean` invariant and its preservation; `Helpers.lean` facts about an update.
- `CB.lean` predicates, roots, edges and their updates; `Dom.lean` selection conditions.
- `Graph.lean` the `SystemCBGraph` and `reach_of` (generic in the snapshot).
- `V20.lean` link conditions of the 20-pod network; `I20.lean` its instance; `Solution.lean`.
- `T4.lean`, `I4.lean`: the same for the 4-pod network (a quick test of the generic proof).

## Log

date: Sat Dec 19 05:45 UTC 2026 — link VCs of the 4-pod tree proved (lessons: solver times out on
word equations from `containsAs` with a fixed AS plus render regexes → `Orig` opaque; receiver AS
in deliver labels; communities facts in interfaces).
date: Sat Dec 19 05:40 UTC 2026 — V20 link VCs all proved (510 classes).
date: Sat Dec 19 05:58 UTC 2026 — generic proof complete; 4-pod instance builds (axioms:
propext, Quot.sound, Classical.choice, Crush.crushSorry, native_decide).
date: Sat Dec 19 06:20 UTC 2026 — 20-pod instance: first attempt crashed (exit 137) in the
instance's configuration bridge (elaboration evaluated the network); moved it to a generic
lemma (`configsAt_of`), rebuilding.
date: Sat Dec 19 06:37 UTC 2026 — DONE. `lake build experiments.fattree.runs.trial.Solution` builds
(~6–7 min from scratch: V20 ~2.5 min, I20 ~3.5 min) and `./check.sh trial plain 20 Reach` passes:
audit ok, comparator "Your solution is okay!", CB-graph found
(`SystemCBGraph.eventuallyStable` via `reach_of`), axioms include `Crush.crushSorry`.

## What is proved / what remains

Everything: `FatTree.Plain.K20.reach` with no `sorry`. Nothing remains.

Notes for the hand review:
- `native_decide` is used on structure only: `structOk` (library `stepCheck` and
  `fwdRouterB`; no OSPF/IS-IS; the configured base/static/generated/announced routes outside the
  block, except edge0_0's connected route, whose configured attributes are checked; no add-path,
  no multipath, no external peers), `connStructOk` (each session's next hop lies in a connected
  subnet of the configuration; session addresses distinct), `hostsB` (hostnames), edge0_0's index,
  its policy names and `exportBgpFromBgpRib`, and `connB` (CB-graph connectivity by `closure`).
  No route propagation is computed.
- All link conditions are `link_classes` (`V20.vcs`); selection by `dominates_vc` (`Dom.lean`);
  edge0_0's redistribution by `route_vc_prepare` then `simp_all`/`crush` (`I20.lean`).
