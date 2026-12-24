# NOTES — FatTree.Guarded.K12.reach

- date: Fri Dec 18 04:31 UTC 2026 — start.
- date: 04:40 UTC — universe U, checks, generic lemmas; all computed facts pass.
- date: 04:48 UTC — **done**: `lake build experiments.fattree.runs.trial.Solution` builds and
  `./check.sh trial guarded 12 Reach` passes ("Your solution is okay!", "the proof uses a
  CB-graph", through `SystemCBGraph.eventuallyStable`).

## Approach
A `SystemCBGraph` of `network.system` with indices `Idx = conn | dconn | reach`
(`Proof.lean`, `graph`); the conclusion is `SystemCBGraph.eventuallyStable` with targets
`(v, reach)` for every router. Everything is proved for a generic network `N`, universe `U` and
origin `o` that pass computed checks (`allFacts N U o = true`), so proofs never unfold the
concrete network; `Facts.lean` evaluates the checks once on the fat tree (`native_decide`).

- **Invariant** `Inv v s`: `KeepsBlock (· == dst) (U v) s` (the router's routes for the
  destination are among a finite list `U v`, `Universe.lean`: a closure of base routes,
  redistribution and imports of neighbours' exports; kept by the library's `step_block` with
  `blockRouterCheck`), `AllFwd s` (`step_fwd`), and every best path is originated
  (non-routing) or has distance ≥ 20 (`bgpCandidates_admin`).
- **Predicates**: `conn` — the main RIB resolves the addresses of all BGP peers (root at every
  router, from connected routes); `dconn` — the origin `edge0_0` has a routing route for dst in
  its main RIB (root); `reach` — some best path for dst that the router's export keeps
  (received from self, or active in the main RIB).
- **Roots**: `conn` everywhere, `dconn` at `edge0_0`, `reach` at `edge0_0` from its own `dconn`
  (redistribution of the connected route; `bgpCandidates_orig`, `localBest_network` in
  `Generic.lean`).
- **Edges** (`cbEdges`, computed): `u.reach → v.reach` (own `[conn]`) over each link whose
  every best-like dst route in `U u` is exported by `u` and imported by `v` with a next hop
  among `v`'s peers (`linkCheck`), into a router `v` with no base route for dst and only routing
  dst routes in `U v` (`receiverCheck`). 864 edges: up from `edge0_0`/`aggr0_*` and down
  everywhere. The VC (`reach_edge`) uses `exports_mem_keep`, `bgpCandidates_mem`,
  `selectBgp_nonempty`, `step_main_block`, `isActive_mainRib`.
- **Connectivity**: `(v, reach) ∈ closure roots edges 8` for every `v` (computed), then
  `connected_of_mem_closure`.

## Files
`Universe.lean` (U), `Checks.lean` (Idx, checks, roots/edges), `Generic.lean` (router-update
lemmas), `Facts.lean` (computed facts), `Proof.lean` (VCs, graph, `reach_of_facts`),
`Solution.lean` (the theorem).

## Remaining
Nothing. Build of `Facts.lean` takes ~1.5 min (native_decide in the interpreter).
