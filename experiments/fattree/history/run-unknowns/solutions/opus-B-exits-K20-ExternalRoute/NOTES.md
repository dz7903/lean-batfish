# Notes: FatTree.Exits.K20.external_route

## Status

**Proved.** `./check.sh trial exits 20 ExternalRoute` passes: audit ok, comparator accepts
(only the standard axioms and `native_decide`), and the theorem goes through
`SystemCBGraph.eventuallyStable`.

## Timeline
- 16:35 start. Read the spec, the CB-graph API (`SystemCBGraph`), `Router.update`, and the library lemmas.
- 16:53 `QSort.lean`, `Comm.lean`, `Sim.lean` proved.
- 17:06 `Xfer.lean`, `NoErr.lean` proved; checks in `Checks.lean` pass by `#eval`. Found that the
  library's `Network.stepCheck` is false for this network (see below).
- 17:16 `Facts.lean`, `Ext.lean`, `Update.lean` (invariant) proved; `StepOk2.lean` written.
- 17:21 `Live.lean`, `Graph.lean`, `Solution.lean` done; `check.sh` passes.

## Approach

**CB-graph** (`Graph.lean`, `graph`): a `SystemCBGraph` of `network.system` with
`Adm = Announced network p S []`, indexed by `Idx = conn | sel`.
- Invariant `Inv v` (`Update.lean`): every route is usable for forwarding (`AllFwd`), and every
  route of the main RIB, BGP RIB or best paths for `p` is `Good`. A `Good` route is a BGP route,
  not generated, and has exactly the communities (among the 12 the policies look at, `Mc`) of
  the router's *pattern*: `externalTag` plus the tenants of `S` at cores, and also `downTag` at
  aggregation and edge routers. It also carries no aggregation or edge AS on its path at
  cores and aggregation routers.
- `conn` (`Qc`): the next hops of the router's sessions resolve in its main RIB. This is a root
  at every router (`conn_update`: a connected base route for each next hop, kept usable).
- `sel` (`Qh`): the router selects a best path for `p`. This is a root at cores, which need
  `conn` (`core_update`: the WAN announcement is imported). The edges are the *live* links,
  core→aggregation and aggregation→edge, which need `conn` at the receiver (`link_update`).
- Targets: `sel` at every edge router. Each is connected through `chainOk`: a live link from
  an aggregation router that has a live link from a core. The requirement then follows from
  the targets plus the invariant: the pattern contains `externalTag` and exactly the tenants
  of `S`.

**Arbitrary routes vs. computation.** The prefix, AS paths, MEDs and the other communities are
  unknown, so the policies are reasoned about relationally:
- `Sim.lean` (`sim_all`): two runs of the policy interpreter, on routes that agree on the
  membership of the communities in `M` (and on route-filter-list membership of the network),
  agree on acceptance and keep outputs related. The AS paths are carried by an arbitrary
  relation `Q`. This holds for a fragment of policies (`okS`/`okE`/`okM`) that is checked by
  computation.
- `Xfer.lean`: the same for `exportRoute` and `importRoute` (eBGP, always-allow-AS-out).
- `Checks.lean`: each real route is related to a closed *representative* of its pattern, and
  the checks evaluate the representative over every link (`linkSafe`, `linkLive`), at the WAN
  (`wanOk`) and along the chains (`chainOk`). This is done for each of the 72 lists `S` of
  one or two tenants (`allS`). `routerOk` covers per-router facts: fragment policies, no
  statics/aggregates/OSPF, base routes and route-filter lists inside the fabric blocks, and so on.
- `Facts.lean` turns the checks into statements about real routes (`link_safe`, `link_live`,
  `wan_safe`, `wan_live`), and `Ext.lean` covers the external prefix
  (route-filter lists, base routes).

**Update success.** The library's `Network.stepCheck` is false here: its `csmOk` rejects
  community lists compiled to `acl` (e.g. `BLOCK-AGGR5_0` on cores). `StepOk2.lean` is therefore a
  renamed copy of `LeanBatfishLib/Lemmas/Model/StepOk.lean` whose policy condition is
  semantic (`PolOk`: `process` never fails). That condition is established either by the
  library's `callOk` or by `NoErr.lean` (`process_ok_frag`: fragment policies never fail).
  `Network.stepCheck2` holds by `native_decide`.

**Other.** `QSort.lean` proves that `Array.qsort` permutes its input. This is needed for
  community membership of `CommunitySet.ofArray`; the helpers are private, so it uses
  `module` / `import all Init.Data.Array.QSort.Basic`.

## Evaluation
- `native_decide`: `routersOk network`, `network.stepCheck2`, and `allS.all (sOk network)`.
  Building `Solution` takes about 35 s.
