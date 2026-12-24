# NOTES — FatTree.Open.K20.reach_despite_failures

date: Tue Dec 22 01:22 UTC 2026 (start)
date: Tue Dec 22 02:19 UTC 2026 — `./check.sh trial open 20 ReachDespiteFailures` passes
(audit ok, comparator ok, CB-graph found, Crush.crushSorry among the axioms).

## Status
**Proved**, no `sorry`. Nothing remains.

## Approach

### Interfaces (`Defs.lean`)
- Block = {dst} (10.0.0.0/24). The routes a router may hold for it are a predicate per role
  (`roleOf`, by hostname): 0 = edge0_0, 1 = other edge routers, 2 = aggr0_*, 3 = aggr p≥1,
  4 = cores. `IfP k r` speaks of the AS-path rendering (regexes `reOrig` = FromOrigin's
  `(^| )4200000200$`, `reC`, `reAP`, or `""`/`"4200000200"`), the communities 65000:1 (DOWN),
  NO_ADVERTISE/NO_EXPORT, `nonRouting`, BGP-ness, and for edge0_0 the protocol and
  `receivedFrom = self`. The regexes have no repetition (`+`, `*`): the regex tooling of the
  library needs that, and the paths are short anyway (aggr0_1 prepends its AS 3 times).
- Invariant `Inv v = KeepsBlockP block (P v)`, kept by `step_blockP` (`Graph.inv_update`).

### Verification conditions
- `LinksKeep.lean`: `link_classes keep_vc : keepTable` — every BGP link (8010 entries incl.
  main-RIB exports of edge0_0, 32 classes) keeps the receiver's interface. SMT solver (z3).
- `LinksDeliver.lean`: `link_classes deliver_vc : deliverTable` — the links of the CB-edges
  (edge0_0→aggr0, aggr0→core, core→aggr p≥1, aggr→edge; 4000 links, 25 classes) deliver a route
  of the receiver's interface, with next hop the sender's address. SMT solver (z3).
- WAN imports at the cores: `rejectsNet` (library check on configurations) + 
  `import_none_of_rejects`: FROM-WAN denies 10.0.0.0/8.
- `Origin.lean`: edge0_0's redistribution (network statement) keeps its interface / produces a
  route from its connected route (`route_vc_prepare` on literal snapshot configs).
- `Checks.lean`: one `native_decide` on structure only: stepCheck, indices, no OSPF/IS-IS,
  statics/generated/aggregates/announcements outside the block, no add-path, every session's
  next hop is covered by a connected /31 base route, edge0_0 is the only router whose own
  (connected) routes are in the block, config literals of edge0_0 (policy names, hostname
  bridge to the literal snapshot), `rejectsNet` checks.

### CB-graph (`Graph.lean`, `SystemCBGraph`, I = Bool)
- `Q v false = ConnQ`: next hops of v's sessions resolve in its main RIB, and its connected
  route to dst (edge0_0) is in its main RIB. Root (no own) at every router (`conn_update`).
- `Q v true = SelQ`: v selects a best path for dst that it advertises (edge0_0: received from
  self; others: active in the main RIB). Root at edge0_0 with own [false] (`sel_root`), edges
  over the delivery links with own [false] (`sel_edge`).
- Conclusion: `SystemCBGraph.eventuallyStable_chains` with k = 9, targets = all edge routers,
  certificates by `findChains`, checked by `chainsOk` (`certs_ok`, native_decide).
- Requirement: selection from the targets; FromOrigin from the invariant (`orig_of_IfP`).
