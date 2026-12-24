# Notes: FatTree.Open.K12.reach

**Status: proved.** `./check.sh trial open 12 Reach` passes: audit ok, comparator accepts
the solution, it goes through `SystemCBGraph.eventuallyStable`, and its axioms include
`Crush.crushSorry`. A full build takes about 35 s, most of it the 24 link classes in the solver.

## Approach
- **Block:** the destination prefix `dst` only (`Checks.block`).
- **Roles** (`Defs.lean`), by hostname: edge0_0 (e00, router 108), the other edges, aggr0_* (a0),
  the other aggregation routers, and the cores.
- **Interfaces** (`Defs.Iface role`, predicates on route attributes, used through `KeepsBlockP`):
  - AS-path rendering: "" at e00, "4200000200" at a0, regexes `reCore`/`reAggr` at cores and
    other aggrs, and `reOrig` = `(^| )4200000200$` (FromOrigin) everywhere except e00;
  - community 65000:1 (DOWN): absent at e00/a0/cores, present at the other aggrs;
  - no NO_EXPORT/NO_ADVERTISE; BGP, not generated, routing (all except e00);
  - at e00: BGP routes are non-routing and self-originated, and non-BGP routes are connected.
- **Link conditions** (`Links.lean`): one `LinkTable` over all 864 sessions plus the main-RIB export
  links of edge0_0. Labels are (sender role, receiver role, deliver?). Post: the received
  route fits the receiver's interface and is BGP, and on deliver links (e00→a0, a0→edges,
  a0→cores, cores→aggrs, aggrs→edges) a route arrives with next hop = the session's
  remote address. `link_classes` proves all of them with the solver (24 classes).
- **Origination at edge0_0** (`Orig.lean`): `origKeep` (redistribution keeps the interface) and
  `origDeliver` (the connected route is redistributed). Both use `route_vc_prepare`/`route_vc` and
  `crush` on the literal configuration `snapshot.configs[108]!`.
  `Inv.config_e00` links it to the router through `Bridge.config_eq_of_hostname`.
- **Invariant** (`Inv.lean`): `Inv v x := KeepsBlockP block (PI v) x ∧ AllFwd x`, kept by every
  update (`step_blockP` with `BlockRouterP` built from the VCs above, and `step_fwd`).
- **CB-graph** (`Graph.lean`, `Proof.lean`, `Final.lean`): a `SystemCBGraph` with predicates
  - conn: neighbors' addresses resolve in the main RIB;
  - orig: a routing dst route in the main RIB;
  - sel: a selected BGP dst route that is active, or self-originated with `exportBgpFromBgpRib`.

  Roots: conn at every router, and orig, then sel from orig, at edge0_0. Edges: sel at the sender
  plus conn at the receiver give sel at the receiver, over the deliver links. Targets: sel at
  every router, connected by a computed closure (8 rounds). The requirement follows from sel and
  the invariant (`fromOrigin_of_iface`).

## Where computation is used (for the hand review)
- `Checks.allCheck` (native_decide) covers topology and configuration facts:
  - `stepCheck`: updates do not fail;
  - per router: `index = i`, no OSPF, IS-IS, conditional statics or generated routes;
    `fwdRouterB`; local/announced/aggregate prefixes are outside the block; no multipath, no
    add-path;
  - every session's /31 subnet is a configured base route;
  - the configured base routes in the block are only edge0_0's connected route, which is
    non-BGP and of protocol connected;
  - router 108 is the only e00 (hostname, unique host, BGP process = `p0`);
  - the cores' WAN sessions: `rejectsNet dst`, the library's configuration-only check that the
    import policy refuses the prefix. With `import_none_of_rejects` it shows that no WAN route for
    dst is imported. This is not a link of the network, so no solver is involved; it is the
    library's documented check.
- `closure_ok` (native_decide) checks CB-graph connectivity. `parse_orig` checks regex parsing.
  The `covered` check inside `link_classes` also uses computation.
- Every route condition on links and on origination goes to the solver.

## Log
- start: 10:40 UTC
- link VCs: all proved (24 classes, about 12 s)
- edge0_0 origination VCs: proved
- invariant: proved
- CB-graph roots and edges: proved
- Fri Dec 18 11:16:20 UTC 2026: Solution.lean done; check.sh passes
