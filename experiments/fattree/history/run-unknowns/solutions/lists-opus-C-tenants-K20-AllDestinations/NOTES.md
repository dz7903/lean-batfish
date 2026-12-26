# Notes: `FatTree.Tenants.K20.all_destinations`

**Status: not proved.** There is no `Solution.lean`: I did not finish a proof that follows the
rules (CB-graph plus solver) in the 3 hours, and I did not want to submit one with `sorry`. What
exists is below: the interfaces, the link tables, about half of the link conditions checked by
the solver, and the invariant half of the CB-graph proof, which takes the solver's conditions
as hypotheses.

## Timeline
- 20:06 start (`date`: Fri Dec 25 20:06:40 UTC 2026)
- 20:20 analysis: the theorem is very likely true (simulation, see below)
- 20:30–20:50 interface design. Three versions; the first two used regexes on the AS-path
  rendering and quantifiers over `toString`, and the solver timed out on them.
- 20:50 the interface conditions (`keepTable`) pass with the solver on samples
- 20:55 first chunk of `keepTable` (640 links) proved by `link_classes` in about 3 min
- 21:13 `Invariant.lean` compiles: `inv_update`/`inv_empty` for every destination, given
  `VCs`
- 21:15 stopped. The remaining compute (delivery conditions, see below) does not fit in the
  time that is left.

## Is the theorem true?
Very likely yes. I parsed the configurations with a throwaway node script (not part of the
proof) and ran a synchronous BGP simulation of the abstract policy: the communities 65100:t
and 65000:1, local preference, and the AS-path loop check on import. For each of the 200
destinations, every edge router selects a route. Some aggregation and core routers get none
because of closed links. Other facts the scripts found:
- Only edge routers add tenant communities. An edge router tags all of its exports with the
  same 1–2 tenants (`Data.lean`, `edgeTenantsTable`).
- Aggregation routers set local preference 150/200 on routes from edge routers and 100/120 on
  routes from cores, so a route from below always wins.
- 3190 of the 8000 directed sessions are closed to some tenants (`closedIn`). Some edge→aggr
  links are closed to the edge's own tenants; they never deliver its routes.
- Routes from below are not enough on their own. Using only links closed to nobody fails for
  130 destinations, so the interfaces must track tenants.
- All sessions are eBGP with `advertiseInactive`. There is no add-path, OSPF or IS-IS.
  `stepCheck` holds. Locally originated routes have weight 32768, received ones weight 0.

## Design (destination-generic interfaces)
`Defs.lean`, `PathFacts.lean`, `Tables.lean`:
- One block per destination `d = serverSubnet p x`. The interfaces (`AE`, `AEdown`, `AA`,
  `AAdown`, `AC`, put together in `Pv` in `Invariant.lean`) are predicates on attributes and
  **do not depend on `d`**. What the prefix says about the destination is carried by atoms
  that stay opaque to the solver:
  - `Allowed t n` (in `TenOK`): routes for `n` may carry tenant `t`.
  - `OwnerIs`, `OwnerInPod`, `OwnerAS a n`, `AggrOK a n`: who owns `n`. They feed the loop
    checks, stated with `Bgp.AsPath.containsAs` and the tier read arithmetically from the AS
    number (`IsEdgeAS a := a % 1000 / 100 = 2`). Quantified forms such as
    `∀ a, containsAs path a → IsEdgeAS a → OwnerAS a n` work well with the solver. Regexes on
    the rendering, and quantifiers over `toString a`, timed out.

  For each destination, these atoms are decided by computation on prefixes only.
- `keepTable` (`KPre`/`KPost`): the transfer keeps a route inside the receiver's interface and
  reports `receivedFrom = remote IP`. The provenance is for the dominance argument at the
  aggregation routers of the destination's pod. Labels pin the sender (tier, pod, index, an
  edge's tenants) and keep receivers coarse, so classes are shared across receivers.
- `keepMainTable` (`Invariant.lean`): the same for the edge routers' connected routes through
  `transferMain` (`SendFitsP` asks for it).
- `deliverTable` (`DPre`/`DPost`, `Err = False`): over a link not closed to the route's tenants
  (`Avoid`) and whose receiver is not on the path (`Deliverable`), the route is delivered with
  next hop = remote IP. Edge→aggr links closed to the edge's own tenants are left out.
- `VCs.orig`: redistribution of an edge router's connected route, to be proved by `route_vc`
  (one theorem per edge router, on `literal_def` configurations).

## What is proved
- `KeepVc<k>.lean` (16 chunks of `keepTable`, by receiver index `/ 32`): `link_classes` with
  the solver. Chunks 0–3 were built and proved when I stopped (185–197 s each; chunks 0–3 cover the
  links into the first 128 aggregation routers). Chunks 4–15 were still building in the background
  (`lake build experiments.fattree.runs.trial.KeepVc<k>`), so they are not checked.
  Building the whole table in one module was killed (exit 137, probably memory).
- `Invariant.lean` compiles with no `sorry`:
  - checks on the network, by `native_decide`: shape, base routes, `stepCheck`;
  - `blockRouter`: `BlockRouterP` for every router and destination;
  - `send_fits`: from `keepTable`/`keepMainTable` through `sendFitsP_of_main` and `rattr_pv`;
  - `origination_fits`: from `VCs.orig`;
  - `inv_update`, `inv_empty`: the invariant of a `SystemCBGraph` (`KeepsBlockP` with `Pv`,
    and `AllFwd`) for any destination, given `V : VCs`.

## What remains
1. **Delivery conditions** (`deliverTable`). On samples, 47/50 classes passed after the fixes;
   the 3 failures were links closed to the edge's own tenants, which are now filtered out.
   But the classes are per link (the receiver's AS must be a literal for the loop check), at
   about 11 CPU-seconds each, so about 1.5 h of wall time for 8000 links. That did not fit.
   Ideas: find a way to share classes across receivers, or put only the links the CB-graphs
   use in the table.
2. `keepMainTable` (about 2000 links) and the 200 origination `route_vc` theorems. One trial on
   `edge0_0` needed `Bgp.fromMainRib` and `Option.isSome_none` in the unfolding list. After
   that it still timed out, so the precondition probably needs more facts.
3. **CB-graph** (not written): `I = Bool`.
   - `false` (conn): the main RIB resolves every BGP neighbor (roots: `mainRib_nonempty`,
     `AllFwd`, `resolvable_mainRib`). At the destination, its connected route is in the main
     RIB (`bestBy_least`, admin 0 vs 20).
   - `true` (route): a route for `d` in `bgpBest`, and "not from above" at the destination edge
     (weight dominance) and at the aggregation routers of its pod (local-preference dominance,
     `dominates_vc`). Root at the destination: origination, `localBest`, `selectBgp_nonempty`.
     Edges: destination → aggregation of its pod → cores → aggregation of other pods → edge
     routers, over links not closed to the destination's tenants. The edge proof uses the
     delivery condition, an `exports_mem` variant for `advertiseInactive`, `bgpCandidates_mem`
     and `selectBgp_nonempty`.
   - Connectivity: a fast Boolean reachability check with a soundness lemma, since `connected`
     on 4000 edges × 200 destinations would be too slow. Conclude with
     `SystemCBGraph.eventuallyStable`.

## Files
- `Data.lean`: generated data (edge tenants, closed links by receiver), checked by the solver
  where it is used.
- `PathFacts.lean`, `Defs.lean`: interfaces. `Tables.lean`: link tables and chunks.
- `KeepVc0..15.lean`: interface conditions by `link_classes`.
- `Invariant.lean`: the invariant and its preservation.
- The node scripts that generated `Data.lean` are in `/tmp/ana/` and are not part of the
  solution.

## Final state
- `date` at the end: Fri Dec 25 21:15 UTC 2026 (stopped early: the remaining solver work
  takes about 2 hours on 16 cores, more than the time left)
- No `Solution.lean`, so `./check.sh trial tenants 20 AllDestinations` fails with
  "no …/Solution.lean". The theorem is not proved.
- The modules here do not use `sorry`, `axiom`, `#eval`, `KeepsBlock` or `step_block`.
  `Invariant.lean` builds; it states its route conditions as the hypothesis `VCs`.
