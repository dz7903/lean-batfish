# NOTES — FatTree.Guarded.K12.reach_despite_failures

- start: Fri Dec 18 05:47:19 UTC 2026
- 05:57: computed data and checks pass (`Data.lean`, `Checks.lean`)
- 06:01: whole proof compiles; `./check.sh trial guarded 12 ReachDespiteFailures` passes
  ("Your solution is okay!", "the proof uses a CB-graph": `SystemCBGraph.eventuallyStable_chains`)
- 06:02: done (status: **proved**, nothing remains)

## Approach

A `SystemCBGraph` of `network.system` (`Sol.G`, in `Solution.lean`), concluded with
`SystemCBGraph.eventuallyStable_chains` with `k = 5`, `F₀ = F`.

- **Indices** (`Idx`): `conn` (the main RIB resolves the remote addresses of the router's BGP
  sessions, and holds the router's own connected route for the destination, if any) and `sel`
  (the router has a best BGP path for `10.0.0.0/24` whose distance is ≥ 1 unless it is
  non-routing; that excludes the connected route).
- **Invariant**: `KeepsBlock blk (UU v) x ∧ AllFwd x`. The block is the destination prefix.
  `UU v` is the closure of the routes for the destination that router `v` can originate or
  receive (`Data.lean`, `U0`; 2/12/72 routes per router). It is preserved by
  `step_block` (`Network.blockRouterCheck`, checked by `native_decide`) and `step_fwd`.
  Updates never fail (`update_ok`, `stepCheck`).
- **Roots**: every router reaches `conn` in every update (`conn_of`: connected routes enter
  the main RIB, they are forwarding, and the only routing route for the destination at
  `edge0_0` is its connected route). `edge0_0` reaches `sel` once its old main RIB holds its
  connected route (`root_sel`: the `network` statement redistributes it, `localBest` and
  `evictSameSource` keep a candidate for the prefix, `selectBgp_nonempty`).
- **Edges**: for every BGP link `u → v` over which every route of `UU u` for the destination
  (with distance ≥ 1 or non-routing) is exported, imported, and gets a next hop among `v`'s
  session addresses (`edgeOkB`, computed; 864 edges), `sel u` + `conn v` ⇒ `sel v` after the
  update (`edge_sel`: sessions advertise inactive routes, `exports_mem_adv`,
  `bgpCandidates_mem`, `selectBgp_nonempty`; `goodB` by `bgpCandidates_admin`).
- **Chains**: for each of the 72 edge routers, `findChains` finds 6 link-disjoint chains;
  `chainsOk … 5` is checked by `native_decide` (`chains_ok`).
- Failed links: `bothWays F` contains only pairs of distinct routers (no BGP self-links,
  checked), each the same link as one of `F`.

## Files

- `Data.lean`: computed data (the route closure `UU`, roots, edges, targets, certificate) and
  the Boolean checks.
- `Checks.lean`: the checks, by `native_decide`.
- `Lemmas.lean`: generic lemmas about one update (`exports_mem_adv`, `localBest_net`,
  `bgpCandidates_orig`).
- `Graph.lean`: invariant, predicates, and the verification conditions.
- `Solution.lean`: the CB-graph `G` and the theorem.

`attribute [local irreducible] network` is used only to keep the elaborator from unfolding the
large model term (it does not change what the kernel checks).
