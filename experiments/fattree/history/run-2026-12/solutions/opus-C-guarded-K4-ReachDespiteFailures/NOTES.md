# NOTES — FatTree.Guarded.K4.reach_despite_failures

Status: **proved**. `./check.sh trial guarded 4 ReachDespiteFailures` passes (comparator OK,
CB-graph theorem `SystemCBGraph.eventuallyStable_chains` used, axioms include
`Crush.crushSorry`).

## Timeline (intermediate times approximate)

- 2026-12-09 23:38 UTC: start.
- 23:58 UTC: link conditions (keep / keepMain / deliver, 160 links) proved by `link_classes`.
- 00:05 UTC: redistribution conditions at edge0_0 (`route_vc`), structural facts
  (`native_decide`), invariant kept by every update.
- 00:09 UTC: CB-edge condition and CB-root condition at edge0_0 proved.
- 00:11 UTC: CB-graph, chains and `Solution.lean` done; `check.sh` passes.
- 00:13 UTC: `conn` restated on tables and attributes (no list of routes); `check.sh` passes again.

## Approach

Modules (all in this folder):

* `Defs.lean` — block = the destination 10.0.0.0/24. **Symbolic interfaces** `Iface` by role
  (`roleOf`): edge0_0 (`e0`), pod-0 aggregation routers (`a0`), cores, other aggregation routers
  (`a`), other edge routers (`e`). They constrain the AS-path rendering (`= ""`,
  `= "4200000200"`, regexes `reCore`, `reA`), membership of DOWN (65000:1), no-advertise and
  no-export, `generated`, `nonRouting`, `receivedFrom` (at edge0_0). The `LinkTable` `table`
  lists every BGP link with three labels: `keep` (BGP routes stay within the receiver's
  interface and are BGP routes), `keepMain` (main-RIB routes exported directly), and, on links
  where a route must cross (`deliverable`: e0→a0, a0→core, a0→e, core→a, a→e), `deliver` (a
  route arrives, with the sender's address as next hop and the destination as network).
* `Links.lean` — `link_classes links_ok : table` (identifiers not abstracted,
  `smt.classes.ids false`: 160 classes, all discharged by the solver; about 15 s).
* `Redist.lean` — edge0_0's redistribution, by `route_vc` + `crush`: what it originates fits
  its interface (`redist_keep`), and its connected route is originated (`redist_deliver`).
* `Struct.lean` — `native_decide` on structure only: topology/sessions, no statics, generated,
  OSPF, IS-IS, announcements, external peers, add-path; Cisco export from BGP RIB, no
  multipath; the connected/local routes of the interfaces (distance 0, metric 0, which ones
  are in the destination block — only edge0_0's connected subnet — and that each session's
  peer address lies in a connected /31); `stepCheck`; edge0_0's policy names and hostname.
* `Inv.lean` — invariant `Inv v = KeepsBlockP block (Iface (roleOf v))`; `BlockRouterP` of
  every router from `links_ok` (`send_fits`) and `redist_keep`; `inv_update` via
  `step_blockP`.
* `Steps.lean` — the main RIB after an update (`step_main`), predicates `Q`:
  `conn` (peers' addresses resolve in the main RIB; at edge0_0 a connected route to the
  destination is in it) and `best` (a selected BGP route for the destination, active in the
  main RIB or originated by the router); `conn_update`; `exports_mem'`.
* `Edge.lean` — `edge_vc`: the CB-edge condition (neighbor in `best`, own `conn` ⇒ `best`),
  through the link's `deliver` condition.
* `Root.lean` — `root_vc`: edge0_0 reaches `best` from its own `conn` (its connected route is
  redistributed; every candidate fits its interface, so the selected one is originated).
* `Graph.lean` — `graph : SystemCBGraph network.system (Quiet network) Idx {}`; roots: `conn`
  at every router, `best` at edge0_0 (own `conn`); edges: `best → best` over every
  deliverable link (own `conn`). `cert_ok`: every edge router's `best` ends 2 link-disjoint
  chains (`findChains`, checked by `chainsOk` with `native_decide`).
* `Solution.lean` — `eventuallyStable_chains` with `k = 1`, `F₀ = F`.

## Remarks for the reader

* `native_decide` is used on the structure listed above; the only routes it looks at are the
  routers' configured connected/local routes (their prefixes, distance, flags), i.e.
  configuration literals. No condition about routes carried by BGP links is decided by
  computation: those are `link_classes` (solver) and `route_vc` (solver).
* The localBest lemma (`localBest_net`) is an induction over one list inside a single update,
  not an argument about stability.
