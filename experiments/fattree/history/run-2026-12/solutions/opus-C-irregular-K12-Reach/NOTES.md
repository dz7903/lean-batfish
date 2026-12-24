# NOTES — FatTree.Irregular.K12.reach

Started: Fri Dec 18 21:16 UTC 2026

## Approach

A `SystemCBGraph` of `network.system` (Adm = `Quiet`, `empty = {}`), concluded with
`SystemCBGraph.eventuallyStable` (`Graph.lean`, `reach_of`).

- **Invariant** (symbolic): `Inv v := KeepsBlockP blk (PT (tierOf v))`, block = the destination
  10.0.0.0/24, with one predicate on route attributes for each tier (`Defs.lean`, `PT`):
  - `edge0_0`: not generated; if BGP, path renders `""`, no 65000:1, NO_ADVERTISE, NO_EXPORT;
  - aggregation routers of pod 0: BGP, path `"4200000200"`, none of those communities;
  - cores: BGP, path matches a finite regex (an aggregation AS of pod 0, possibly the drained
    `4200000101` four times, then `4200000200`), none of those communities;
  - other aggregation routers: BGP, core AS then a core path, with 65000:1 (went down);
  - other edge routers: any BGP route.
  Kept by every update via `step_blockP`, with `BlockRouterP` built from the link conditions.
- **Converged predicates** (`Q`, on tables and attributes): `conn` (the BGP neighbors'
  addresses resolve in the main RIB), `orig` (edge0_0's main RIB has its connected route for the
  destination), `sel` (a best path for the destination, with BGP attributes).
- **CB-roots**: `conn` at every router (connected /31s have distance 0, `mem_mainRib_zero`);
  `orig` at edge0_0; `sel` at edge0_0 with own `[orig]` (redistribution, `bgpCandidates_orig`).
- **CB-edges**: `sel` → `sel` with own `[conn]` over the links edge0_0 → aggr0_*, aggr0_* → cores,
  aggr0_* → edge0_*, cores → other aggregation routers, those → their edges (`delivers`). The
  delivery uses the session's `advertiseInactive` (`exports_mem_adv`), the link's triple
  (`through_of_triple`), `bgpCandidates_mem` and `selectBgp_nonempty`.
- **Connectivity**: `closure roots edges 10` contains every `(v, sel)`, by `native_decide`.

## Solver conditions

- `LinksE.lean`: the 12 links from edge0_0 (BGP and main-RIB exports), `link_classes` with
  `smt.classes.ids false`, discharged by the solver (gives `Crush.crushSorry`).
- `Links.lean`: the other 1688 links (83 classes), `link_classes` with `smt.classes.checked`:
  regex facts decided by `regular` (kernel), the rest by decide/simp/crush. About 13 min to build.
  With identifiers abstracted, the unchecked classes time out in z3 and in cvc5.
- `Origin.lean`: edge0_0's redistribution policy (`route_vc`): what it originates fits its
  interface and is BGP; its connected route gives a route. Its config/policy as `literal_def` and
  `rfl`.
- `native_decide` checks only structure: indices, OSPF/IS-IS absent, sessions (sender in range,
  no add-path, advertise-inactive), connected routes covering neighbor addresses, config literals
  / hostnames, tiers, and CB-graph connectivity.

## Library quirks met
- `staged_prepare` fails with "simp made no progress" when a class's goal is already in normal form
  (edge0_0 → aggr0 with abstracted ids); fixed by not abstracting ids for edge0_0's links and
  writing the delivering precondition as an `if` on `deliver`.
- `regular` needs repetition-free regexes; the interfaces use finite alternatives.
- Native `regular` creates `native_decide` axioms that `link_classes` cannot carry over from its
  parallel jobs: the kernel mode is used.

## Milestones
- 21:22 setup; interfaces and link table.
- 22:05 checked mode of link_classes works on hard classes; 22:25 all classes but edge0_0's.
- 22:30 Origin.lean proved; 22:45 Graph.lean compiles (`reach_of hvc`).
- 22:54 Solution builds; axioms lacked crushSorry → edge0_0's links moved to solver mode
  (`LinksE.lean`).
- 22:55 running `./check.sh trial irregular 12 Reach` (about 25 min, most of it building `Links`).
- 23:20 check passed: audit ok, comparator "Lean default kernel accepts the solution", CB-graph
  found (`SystemCBGraph.eventuallyStable`), axioms include `Crush.crushSorry`.

## Status
**Done.** `FatTree.Irregular.K12.reach` is proved and passes `./check.sh trial irregular 12 Reach`.
Nothing remains.

## For the reader of the rules
The `native_decide` checks `chk_base`, `chk_baseOut`, `e00_ok` and `linkOk` read the routers'
*connected* routes (`Router.base`, built from the interfaces of the configuration): that they
have no BGP attributes, that only edge0_0's lies in the destination block, that edge0_0 has a
connected route for 10.0.0.0/24 of distance 0, and that each BGP neighbor's address is covered by
a connected route of distance 0. These are configuration literals, not routes that BGP links
carry; no check by computation is about the routes in the interfaces.
