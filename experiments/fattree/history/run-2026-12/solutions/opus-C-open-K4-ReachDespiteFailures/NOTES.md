# Notes: FatTree.Open.K4.reach_despite_failures

Started: Thu Dec 10 04:27 UTC 2026. **Status: proved**; `./check.sh trial open 4
ReachDespiteFailures` passes (audit ok, comparator ok, CB-graph found, solver used).
A clean build of the folder takes about 1 minute.

## Approach

- **Interfaces** (`Defs.lean`, `P v`): predicates on a route's attributes. They cover the
  rendering of the AS path (exact strings), the communities (`DOWN` 65000:1, `NO_ADVERTISE`,
  `NO_EXPORT`, by membership), `nonRouting`, `generated`, and for edge0_0 `receivedFrom = self`.
  Only edge0_0 originates 10.0.0.0/24. The cores refuse it from the WAN (prefix list
  INTERNAL). Every other router can hold it over one fixed path shape (aggr0_1 is drained, so
  its AS appears 4 times). `Pb12` is edge0_0's BGP-only interface, and `Pk` is what a BGP RIB
  may receive.
- **Invariant**: `KeepsBlockP (· == dst) (P v)`, kept by `step_blockP` (`Inv.lean`).
  - The 64 BGP links plus edge0_0's 2 main-RIB exports (`transferMain`) are the `keepTable`.
    `link_classes` proves them with the solver (`Keep.lean`).
  - edge0_0's origination (redistribution policy with the `network` statements) is proved by
    `route_vc` (`Origin.lean`).
  - The WAN imports at the cores use the library's configuration check `rejectsNet`.
- **CB-graph** (`Graph.lean`, `SystemCBGraph`, index `Pd = conn | sel`):
  - `conn v`: the main RIB is `mainRib` of offers that include the router's base routes, so the
    addresses of its BGP neighbors resolve. It is a root at every router.
  - `sel v`: the router selects a BGP route for dst that it exports (active in its main RIB,
    or self-originated). It is a root at edge0_0 with own `[conn]`
    (`root12_update`, delivery by `orig12_deliver`, solver).
  - CB-edges: the 32 links of `cbLinks` (edge0_0 → aggr0_x → edge0_1 / cores → aggr p_i →
    edge p_x), each with own `[conn]`. Their delivery conditions are the `delivTable`,
    proved by `link_classes` (`Deliv.lean`).
- **Failures**: `SystemCBGraph.eventuallyStable_chains` with k = 1. Every edge router ends 2
  link-disjoint chains (`findChains`, checked by `chainsOk` under `native_decide`).
- **Requirement**:
  - Edge routers have `sel`.
  - Every selected route fits its interface, and `P_origin` gives `FromOrigin`. That step
    uses the solver on the regex `(^| )4200000200$`; the regex is parsed by `parsesTo` /
    `native_decide`.

## What `native_decide` checks

Topology and configuration facts only, with no route for the destination:
- sizes, indices and hostnames (`Facts.lean`);
- `structOk`: static/generated/OSPF/IS-IS routes outside the block, no add-path, no
  multipath, `exportBgpFromBgpRib`, and that each BGP neighbor's address lies in a connected
  base route of distance 0;
- `rejectsNet` for the WAN sessions;
- edge0_0's connected route to 10.0.0.0/24 and its BGP process numbers (`facts12`);
- `stepCheck`, `cbLinks`, the chain certificates and regex parsing.

`structOk` and `facts12` do read configuration base routes (connected/local routes), which are
configuration literals.

## Files
Defs (interfaces, link tables), Keep / Deliv (solver), Origin (solver), Origination
(localBest lemma), Facts, Iface, Inv, Lemmas, Graph, Solution.

## Log
- 04:27 start.
- 04:43 keep and delivery link conditions proved by the solver.
- 04:56 invariant (`inv_update`) proved.
- 05:00 CB-graph, edge and root lemmas proved; Solution compiles.
- 05:03 `check.sh` passes. `literal_def` was replaced by plain defs, so the folder adds no
  declarations at build time.
