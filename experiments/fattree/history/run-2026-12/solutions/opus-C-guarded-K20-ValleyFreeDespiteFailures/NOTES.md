# NOTES — FatTree.Guarded.K20.valley_free_despite_failures

## Status: PROVED
`./check.sh trial guarded 20 ValleyFreeDespiteFailures` passes (comparator OK, CB-graph found:
`SystemCBGraph.eventuallyStable_chains`, axioms include `Crush.crushSorry`). Done 22:13.

## Approach
- **Block** = the destination 10.0.0.0/24. Routers get **roles** by hostname: e00 (edge0_0), e0
  (other pod-0 edges), a0 (pod-0 aggregation), core, aggr (other pods), edge (other pods).
- **Interfaces** (`Interfaces.lean`): one predicate on route attributes per role, used through
  `KeepsBlockP`: AS-path rendering matched by a regex per role, `DOWN` (65000:1) membership,
  absence of NO_ADVERTISE/NO_EXPORT (`Clean`), protocol/generated/nonRouting flags; edge0_0
  holds its connected route or its own originated route (empty path, received from self).
- **Solver VCs** (`Table.lean`): `fitsTable` (all 8000 BGP links + main-RIB export of edge0_0;
  the transfer keeps routes in the receiver's interface) and `deliverTable` (links of the CB-graph
  edges: a route is delivered with the sender's address as next hop), both by `link_classes`
  (z3). `Origin.lean`: edge0_0's redistribution turns its connected route into its own route
  (`route_vc`, on the literal policy obtained by `reduceClosed`).
- **Invariant** (`Inv.lean`): `BlockRouterP` for every router, from the solver VCs and checks on
  the configuration; `step_blockP` gives `inv_update`.
- **CB-graph** (`Graph.lean`, `Live.lean`, `Main.lean`): indices `conn` (main RIB resolves the
  neighbors' addresses; edge0_0 holds its servers' connected route) and `sel` (a best route for
  dst that the router exports: active in its main RIB, or for edge0_0 its own route). Roots:
  `conn` everywhere, `sel` at edge0_0 (needs its own `conn`). Edges along valley-free
  directions (e00→a0, a0→core, a0→e0, core→aggr, aggr→edge), each needing the receiver's `conn`.
  Chain certificate (`findChains`, checked by `chainsOk`, native_decide): >9 link-disjoint
  chains to every edge router, so `eventuallyStable_chains` handles any 9 failed links.
- **Valley-freeness** (`Render.lean`): `Regex.find` on the rendering = membership in the
  regex's finite language (`find_iff_inRe`); its words are enumerated (`Re.words`, proved sound)
  and each checked (`reOk`, native_decide) to be the rendering of AS numbers whose tiers climb
  then descend; the rendering determines the path (`toList_of_render`, via
  `String.toList_split_intercalate`).
- **Instantiation** (`Facts.lean`, `Solution.lean`): everything is proved for a generic network
  `N` with the facts as hypotheses (elaborating `network.routers[i]` directly hits the recursion
  limit), then instantiated with `network`.

## Computation (native_decide) — what it checks
Configuration/topology only: router processes and sessions (`routerB`: no OSPF/IS-IS, no
statics/aggregates/announcements, multipath off, connected route of each link's subnet and of
edge0_0's server subnet in the base routes — configuration-derived connected routes, no BGP
route), `stepCheck`, configs/hostnames bridge, roles, edge0_0's BGP process literals, the
CB-graph chains, regex word sets (`reOk`), the AS→tier table (`tierOfAs`).

## Log
- 21:21 start. 21:45 fits table proved (needed to unfold `down`).
- 21:40 deliver table (needed `Clean` in interfaces).
- 21:50 invariant proved. 22:00 liveness (roots, edges) proved.
- 22:05 regex→valley-free bridge; generic assembly.
- 22:13 instantiation done; check.sh passes.
