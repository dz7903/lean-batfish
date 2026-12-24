# Notes: FatTree.Irregular.K4.reach_despite_failures

## Status
**Proved.** `./check.sh trial irregular 4 ReachDespiteFailures` passes (audit, comparator,
CB-graph use: `SystemCBGraph.eventuallyStable_chains`).

## Approach
A `SystemCBGraph` of `network.system` (`Solution.lean`, `graph`); the conclusion comes from
`SystemCBGraph.eventuallyStable_chains` with k = 1 and F₀ = F (the failed links, both ways).

- **Invariant** `Inv v x`: `KeepsBlock (prefix = dst) (U v) x ∧ AllFwd x`. The menus `U` are a
  fixpoint of origination / export / import for the destination (`Graph.menuStep`, 8 rounds;
  stable after 5), checked closed by the library's `blockRouterCheck` (`step_block`), and
  `step_fwd` for AllFwd.
- **Predicates** (`Pred`): `ready` (next hops of all sessions resolve in the main RIB),
  `conn` (edge0_0's main RIB has a routing dst route of distance < 20, i.e. the connected one),
  `has` (bgpBest has a dst route from `good v` — menu routes that are non-routing or have
  distance ≥ 20 — kept for export: originated locally, or active in main).
- **Roots**: `ready` at every router (base connected routes win in main: BGP routes have
  distance ≥ 20 by `bgpCandidates_admin`); `conn` at edge0_0; `has` at edge0_0 with own
  `[conn]` (network statement redistributes the connected route; `localBest_network`).
- **Edges**: `has` u → `has` v with own `[ready]`, for each session u→v passing `edgeOkB`
  (every `good u` route exported to v is imported, for dst, with a next hop in v's session IPs).
  31 edges (only valley-free directions survive the policies).
- **Chains**: `findChains` (untrusted, run on roots with `own` stripped since its search only
  starts from free roots) gives 2 link-disjoint chains per edge router; `chainsOk` checked by
  native_decide.
- Generic lemmas (any network) are in `Generic.lean`: `exports_mem'`, `localBest_network`,
  `step_facts`, `best_admin`, `has_of_cand`, `cand_of_edge`, `ready_root`, `conn_root`,
  `cand_of_origin`. Network-specific computations in `Graph.lean`.

## Log
- Thu Dec 10 08:52 UTC 2026: started; explored library; computed menus (fixpoint after 5 rounds).
- ~09:00: generic lemmas compiled.
- Thu Dec 10 09:05:48 UTC 2026: Solution builds; check.sh passes.
