# NOTES: FatTree.Plain.K12.valley_free_despite_failures

Started: Fri Dec 18 03:24 UTC 2026. **Status: proved.** `./check.sh trial plain 12 ValleyFreeDespiteFailures`
passes: the audit is ok, comparator accepts the proof, and uses-cbgraph finds
`SystemCBGraph.eventuallyStable_chains`. Finished Fri Dec 18 03:59:01 UTC 2026.

## Approach
A `SystemCBGraph` over `network.system` with `Adm = Quiet`. The conclusion comes from
`SystemCBGraph.eventuallyStable_chains` with k = 5: each edge router gets 6 link-disjoint chains,
and a native_decide check (`chainsOk`) verifies them. The failed links `bothWays F` are matched to
`F` with `sameLink`. The proof does no induction over time, routers or distances of its own.

* **Locations** (`Defs.lean`): O = edge0_0, E0/A0 = other edge/aggregation routers of pod 0,
  C = cores, A1/E1 = aggregation/edge routers of the other pods. They form a tree
  O-A0-{E0,C}, C-A1-E1 with depths 0,1,2,2,3,4. `asLoc` maps an AS number to its router's
  location, the same way `tierOfAs` does.
* **Invariant** `Inv v` (`Update.lean`): every BGP route for dst in `bgp`/`bgpBest` is `Good`.
  At edge0_0, Good means it is one of the computed redistributions of its connected route
  (`origins`), and edge0_0's main-RIB dst routes are its connected route `c0`. At any other
  router, Good means the AS path maps to a walk of locations from O to the router, with
  weight 0, LP 100, communities `dropNonTransitive {}`, protocol bgp, and origin mechanism learned.
  `inv_update` proves that updates keep it. Redistribution of dst at other routers is ruled out
  by the library's policy-bound analysis (`accCall`).
* **Predicates** `Q` (`Converge.lean`):
  * `best`: bgpBest has a dst route, and every dst route in bgpBest has AS-path length ≤ the depth.
  * `conn`: c0 is in the main RIB.
  * `res u`: the address of neighbor u resolves.
  Roots: `conn` at o, `best` at o (own [conn]), and `res` for every link. Edges: for every link
  u→v with depth(v) = depth(u)+1, `best`→`best` with own [res u]. `edge_best` uses BGP dominance
  (`selectBgp_dominant`, `beats_of_prefCmp`): every candidate has the same weight, LP and protocol,
  so the shorter AS paths win.
* **Edge routers**: a walk from O no longer than the depth of its end is the canonical one
  (brute force over location lists, `Walks.lean`). Its tiers go up and then down.

## Files
* `PathFrame.lean`: a copy of the library's `process_admin` frame proof for (asPath, nextHop),
  for configurations without prepend/exclude/removePrivateAs/setNextHop.
* `StdPolicy.lean`: Batfish's default peer export policy accepts every route.
* `Semantics.lean`: export/import specs, `exports_from`, `exports_mem'` (advertise-inactive),
  `localBest_network`, `mem_mainRib_of_min`.
* `Cands.lean`: a copy of `bgpCandidates_from` that keeps the policy's name, and `cands_originated`.
* `Defs.lean`/`Facts.lean`: computed checks (native_decide) and their unpacking.
* `Paths.lean`: AS paths as lists of locations, and their relation to `pathTiers`.
* `Update.lean`, `Converge.lean`, `Graph.lean`, `Solution.lean`: as described above.

## Milestones
- 03:34 PathFrame done
- 03:4x Semantics, Defs, Facts compile
- 03:5x Update (inv_update), Converge roots done
- 03:57 all verification conditions proved
- 03:59 Solution assembled; check.sh passes
