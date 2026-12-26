# NOTES — FatTree.Exits.K4.external_route

date: Fri Dec 25 07:22:36 UTC 2026 — start
date: Fri Dec 25 08:20 UTC 2026 — **done**: `./check.sh trial exits 4 ExternalRoute` passes
(audit ok, comparator: "Your solution is okay!", uses-cbgraph: `SystemCBGraph.eventuallyStable`).

## Evidence the theorem is true (before proving it)
`scratch/Simulate.lean.txt` (not a module; copy to /tmp to run) iterates the network with a WAN
announcement at every core for all S = [a,b]: every router ends with one best route for the
prefix, with 65003:1 and exactly the tenants of S. Closed links: aggr0_1–core3 (tenants 2,7),
aggr1_0–core1 (7), aggr2_0–core1 (7).

## The proof (CB-graph)
`Solution.lean`: a `SystemCBGraph` of `network.system`; the conclusion comes from
`SystemCBGraph.eventuallyStable`. Index `Idx = conn | has`.
* `Graph.lean`: CB-roots `(v, conn)` for every router (own = []) and `(core, has)` (own = [conn]);
  CB-edges `core → aggr` on links open to every tenant (core0→aggrX_0, core2→aggrX_1) and
  `aggr → edge` (own = [conn]); targets `(edge, has)`; connectivity by `native_decide`.
* `Inv.lean`: `Inv v x` = every route is forwarding (`AllFwd`, library) and every route for p
  in the BGP RIB, best paths and main RIB is `Good`: tracked communities (65003:1 present,
  NO_EXPORT/NO_ADVERTISE absent, 65000:1 present unless at a core), `ForTenants S`, BGP route,
  AS path WAN-only at cores, WAN-or-core ASes at aggregation routers.
  `Q v conn` = the main RIB resolves the next hops of v's sessions; `Q v has` = a best path for p.
* `VC.lean` + `Cands.lean`: `inv_update` (candidates for p come only from good neighbor routes
  through the link policies, or from the WAN through the import policy; redistribution,
  aggregates, announcements are excluded).
* `Roots.lean` + `Live.lean`: `root_update` (conn from connected routes; has at cores from the
  WAN announcement, which FROM-WAN accepts: the prefix list FABRIC refuses external prefixes,
  `fabOf_false`), `edge_update` (the route is exported, imported, resolves, is selected).

## Supporting modules
* `Abs.lean`, `Sound.lean`: an exact abstract evaluator of the route-map fragment used by the
  configurations (outcome as a function of which tracked communities the route carries), and its
  soundness against `Policy.process` (`process_sound`), proved with `mvcgen` by fuel induction.
* `Checks.lean`: Boolean checks evaluated by `native_decide` (`routers_ok`, `edges_live`): every
  link keeps good routes good and refuses down-tagged routes going up (`linkSafe`), WAN imports
  (`wanSafe`), live links (`linkLive`), session structure (`linkStruct`). `Facts.lean` unpacks.
* `Comm.lean`: `CommunitySet.ofArray` membership, i.e. `Array.qsort` permutes. qsort's recursion
  is private in core, so a small term elaborator `private_const%` names the private constants
  (`Array.qsort.sort`, `Array.qpartition.loop` and their `eq_def`) — elaboration only, it adds
  nothing to the environment (to read by hand; listed by `audit.sh`).
* `NoFailureK.lean`, `StepOkK.lean`: copies of the library's `Lemmas/Policy/NoFailure.lean` and
  `Lemmas/Model/StepOk.lean` with every declaration renamed `…K` and one change: `csmOkK` accepts
  community-set ACLs (`csm_okK` proves that case). The library's `stepCheck` is false on this
  network because the cores' FROM-WAN uses ACL community lists; `stepCheckK` is true
  (`step_checkK`), giving `update_okK` (updates never fail).

## Pitfall met
Elaborating `network.routers[v]` inside large tactic contexts can hit max recursion (the index
side goal); state such facts as top-level lemmas (`getElem?_fin`, `hold_eq`, `states_val`).
