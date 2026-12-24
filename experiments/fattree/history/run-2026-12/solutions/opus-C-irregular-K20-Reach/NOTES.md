# NOTES — FatTree.Irregular.K20.reach

- Started: Tue Dec 22 08:58:31 UTC 2026
- **Done: Tue Dec 22 09:35 UTC 2026 — `./check.sh trial irregular 20 Reach` passes**
  ("Your solution is okay!", CB-graph found: `SystemCBGraph.eventuallyStable`, axioms include
  `Crush.crushSorry`). No `sorry` anywhere.

## Files
- `Defs.lean`: roles, symbolic interfaces `P` (regexes on the AS-path rendering, community
  membership), and the `LinkTable` of every BGP link (+ edge0_0's main-RIB exports).
- `Vcs.lean`: `link_classes table_vc` — the solver proves all 7848 link conditions (125 classes,
  ~50 s).
- `Lemmas.lean`: export with `advertise-inactive`, `localBest` keeps each prefix.
- `Main.lean`: one `native_decide` structure check (`routerCheck`), config bridge (`cfg_eq`, via
  `config_eq_of_hostname`), `send_fits`, redistribution VC at edge0_0 (`route_vc`),
  `blockRouterP`, `inv_update` (via `step_blockP`, `step_fwd`).
- `Graph.lean`: converged predicates, roots, edges, the `SystemCBGraph`, connectivity
  (`closure … 7` by `native_decide`), `reach_of`.
- `Solution.lean`: `reach := Sol.reach_of Sol.table_vc`.

## Approach
SystemCBGraph over `network.system`, indices `Bool`:
- `false` (conn): own main RIB resolves every BGP neighbor's address; at edge0_0 it also holds
  the connected route of 10.0.0.0/24 (bgp none, connected).
- `true` (sel): the router selects a BGP route for the destination (in `bgpBest`, `bgp = some`).
- Invariant: `KeepsBlockP` for the block {10.0.0.0/24} with interfaces by role, plus `AllFwd`.
  edge0_0: connected route or own route (empty path, untagged, non-routing); aggr0_*: path
  `4200000200`; cores: `^(420000010[0-9] )+4200000200$` (aggr0_1 is drained, prepends 3x);
  other aggrs: `^42001000[0-9][0-9] (420000010[0-9] )+4200000200$` + tag 65000:1; other
  edges: any BGP route. All exclude no-advertise/no-export (otherwise delivery is false).
- Roots: conn at every router; sel at edge0_0 (network statement = redistribution), own [conn].
- Edges (prem sel, own [conn]): edge0_0→aggr0_*, aggr0_*→core, core→aggr (other pods),
  aggr→edge, aggr0_*→edge0_*. Every core keeps its link to pod 0 (checked from the configs).
- Delivery: table VC (solver) + `exports_mem_adv` + `bgpCandidates_mem` + `selectBgp_nonempty`;
  that the selected route has BGP attributes comes from the new state's invariant (edge0_0:
  from `bgpCandidates_fits` with `POrig`).

## Things a reviewer may look at
- `native_decide` checks (`routerCheck`) are on topology and configuration: router indices,
  sessions (add-path, advertise-inactive), no OSPF/IS-IS/external peers, statics/generated/
  announcements/aggregates outside the block, `fwdRouterB` (library check), uniqueness of
  hostnames (bridge), edge0_0's origination policy names. Two of them read the router's
  configured connected routes (`Router.base`): each neighbor's address lies in a connected
  /31, and only edge0_0 has a connected route in the block. No check reads a route carried by
  a link or held in a table.
- The redistribution condition at edge0_0 is proved by `route_vc` (it closes without calling
  the solver); every link condition is proved by `link_classes` with the solver.
- `attribute [local irreducible] network snapshot` only avoids unfolding the big literals.

## Log
- 09:22 found interfaces with which sample classes pass (needed: unfold `down` in
  `link_classes`, exclude no-advertise/no-export).
- 09:25 `routerCheck` proved by native_decide.
- 09:31 `Vcs.lean` builds (all classes).
- 09:33 invariant, roots, edges, graph compiled.
- 09:35 check.sh passes.
