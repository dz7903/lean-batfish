# NOTES — FatTree.Tenants.K40.all_destinations

## Status (summary)

**Not proved.** There is no `Solution.lean`: the theorem is not established, and I did not want
to leave a file with `sorry` that only looks like a solution. What exists:

- `Regexes.lean`: regex constants for AS-path renderings (generated, 160 constants).
- `Defs.lean`: route roles, labels and the `LinkTable` of a network (`tableOf tens N`): the
  per-link verification conditions for `link_classes`, parametric in the network.
- `Proto4.lean`: a 4-pod test harness for `link_classes` on that table (scratch; it currently
  runs only a subset of the labels).

I believe the theorem is **true** (evidence below). The missing parts are listed under
"What remains".

## Timeline
- 2026-12-25 21:16 UTC: start.
- 21:48: route-map simulation done (theorem looks true); first `link_classes` prototype.
- ~22:00: keep-type link classes pass on 4 pods; the delivery classes over core→aggr links
  time out in the solver (40-way regex disjunctions).
- 22:05: interface and label design revised after hitting the AS-path loop check.
- 22:10: found why `cA` cannot be proved (acceptance is invisible to the solver); `dCA`
  proves with a 120 s timeout. Decided not to continue the Lean glue (not finishable in the
  remaining time) and to document instead.

## Findings about the network (checked on the configurations)

- Only edge routers add tenant communities `65100:t`, and each edge tags every uplink export
  with the same set (its tenants, 1 or 2 of 1..8). So every route for the subnet of edge `E`
  carries exactly `E`'s tenants (plus DOWN = 65000:1 and 65010:N tags). Whether a link passes
  it therefore does not depend on which route a router selected.
- In the 40-pod tree, closed links test only tenants 1..4 and DOWN (BLOCK lists: 65000:1,
  65100:1..4; `match community TENANT-1..4`). In the 4-pod tree they also test 5, 7, 8.
- Locally originated routes (network statements) get weight 32768, rf = self, nonRouting.
  Received routes get weight 0. The redistribution policy, resolved for the edge's own
  subnet (`resolvePolicy` with `net := some d`), is the same small tree for every edge:
  `set weight 32768; if protocol ∈ {aggregate,bgp,ibgp} reject else set origin igp; accept`.
- No multipath, no OSPF/IS-IS, no add-path, `exportBgpFromBgpRib = true`, no aggregates,
  no external peers.
- Aggregation routers: FROM-EDGE sets local-pref 200 or 150, FROM-CORE sets 100 or 120,
  so a route from below beats one that went down. Every aggr→edge and core→aggr export adds DOWN.
- **Simulation (evidence that the theorem holds):** a node.js script (in /tmp, outside the
  repo) evaluated the route maps (first matching clause, community lists, additive sets) along
  E → aggr(p,i) → core → aggr(p',i) → edge and E → aggr(p,i) → edge for every destination.
  **Every edge reaches every destination: 0 failures out of 640 000 (destination, edge)
  pairs** at 40 pods (and 0/64 at 4 pods).

## Approach (designed, partly implemented)

Per destination `d = serverSubnet q x` (edge `E`), a `SystemCBGraph` of `network.system`:

- **Invariant** `Inv v = KeepsBlockP (· == d) (P v)`, with `P v` a role predicate depending
  on `v`'s tier and relation to `E`, and on `NoneOf M` (no `65100:t` for the tenants `M` that
  `E` does not tag with):
  - `E`: `RoleOE` (its connected route, its originated route `OrigE`, or received DOWN routes).
  - other edges: `RoleXE` (received, DOWN, weight 0).
  - aggregation router of pod `p`: `RoleA` (not DOWN ⇒ lp ≥ 150, DOWN ⇒ lp ≤ 120), plus
    path facts relative to the holder (not DOWN ⇒ path is one edge AS of pod `p`; DOWN ⇒
    path is "core, aggr, edge" of a pod other than `p`), and `p ≠ q ⇒ DOWN`.
  - core of group `i`: `RoleC` plus "path = aggr of index `i`, edge, of one pod".
  Preservation by `step_blockP`; the BGP send conditions from the link table; the origination
  condition at `E` from the residual of its redistribution policy (`process_vc`), elsewhere
  trivial (`redistribute_bgp`: only BGP routes are in the block).
- **Converged predicates** (index 0: next hops of all sessions resolve — a root from the
  connected /31s; index 1 at `E`: connected route for `d` in its main RIB; index 2:
  "selects a route for `d`", with destination-specific extras: at `E` all bests are
  `OrigE` (dominance by weight), at aggregation routers of pod `q` all bests are not DOWN
  (dominance by local preference, `selectBgp_dominant`), at cores all bests have path in pod
  `q`).
- **CB-edges** along E → aggr(q,i) → core → aggr(p',i) → edge and aggr(q,i) → edge, only
  over links open to `E`'s tenants (closed set of the link ∩ tenants of E = ∅).
- **Link conditions** by `link_classes` on one table for all destinations (`Defs.tableOf`):
  labels say what is asked of a link, and carry only facts of the link itself (sender's or
  receiver's pod/index, the link's closed tenants), so each link has a fixed set of labels.

## What is proved / tested

- `link_classes` on the 4-pod network (`Proto4.lean`, table `tableOf [1..8] K4.network`):
  - all invariant-keeping classes of the labels `tn`, `tnM`, `oeA`, `oeM`, `xeA`, `aE`,
    `aC`, `xaC` and the delivery labels `dOeA` (most) prove, ~1 s of CPU per class;
  - `dCA` (core→aggr delivery, a 39-way disjunction of regex memberships in the
    precondition) times out at the default `crush.timeout` (10 s) but **proves with
    `crush.timeout 120`** (5 classes, 24 s in total);
  - `cA` (core→aggr keep) stays `unknown` even at 120 s: it is not provable as stated (next
    section).
- Lessons for `link_classes` (they cost time):
  - a precondition that allows `r.bgp = none` makes the library's `staged_prepare` fail with
    "simp made no progress" (the goal is just `Q none`); require `r.bgp.isSome = true`;
  - pass `Option.getD_some`, `Option.getD_none`, `Option.isSome_none`, `Option.isSome_some`
    and a lemma `containsAs #[] a = false` in `unfolding`;
  - state an empty AS path as `a.asPath.render = ""` (the solver does not know `#[]`);
  - preconditions must exclude NO_ADVERTISE / NO_EXPORT for deliveries;
  - when `table := { table0 with ... }`, also unfold `table0` and `tableOf`.

## Key obstacle found (22:07): the loop check only informs the solver one way

`add_path_facts` gives the solver `containsAs p a = true → render p = pre ++ "a" ++ post`
(delimited), and nothing for `containsAs p a = false`. So a condition can use "the path does
**not** contain the receiver's AS" (to prove a delivery: assume it does, contradict a regex
on the rendering). But it can never use "the route **was accepted** (no loop), hence its path
avoids the receiver's pod". The `cA` keep condition in `Defs.lean` asks exactly that (for
aggregation routers of pod `p'`: DOWN routes avoid pod `p'`), so it is unprovable as stated,
whatever the timeout (still `unknown` at `crush.timeout 120`). Consequences for the design:

- path facts of an interface must follow from the sender's facts and what the link writes
  (prepends), never from acceptance;
- the fact a far delivery (aggr of pod `p'` → edge of pod `p'`) needs, "the path has no AS of
  pod `p'`", must then come from the destination: the core's routes are in pod `q` because
  only aggr(q,i) sends them (aggregation routers of other pods hold only DOWN routes, which
  they do not send up: label `xaC`). Carrying it to the aggregation routers of other pods by
  a keep condition needs `q` in the label of core→aggr links (39 labels per link, about 14k
  classes), or a converged predicate at those aggregation routers that covers all their
  candidates, not only the converged ones.

## What remains

1. **AS-path facts for deliveries into aggregation and edge routers.** The import drops a
   route whose path contains the receiver's AS, so a delivery condition needs a precondition
   relating the path to the receiver; a label can only carry link facts. The current design
   (holder-relative regexes, "same pod" as a 40-way disjunction) times out in the solver.
   Options: one regex per family with the alternation inside (one membership instead of 40
   disjuncts), cvc5 or a longer `crush.timeout`, or labels with the receiver's AS (exact,
   cheap for the solver, but ~5000 classes at 40 pods).
2. The Lean glue, parametric in the network, from Boolean structural checks decided by
   `native_decide` (tiers, no OSPF/IS-IS/statics/aggregates/externals, distinct remote IPs per
   router, base routes outside the block except `E`'s connected route, `Network.stepCheck`):
   - `inv_update` from `step_blockP` (role case analysis per link);
   - the roots and CB-edges (exports of the source's best: `exports_mem`, or rf = self at `E`;
     the delivery triple; `bgpCandidates_mem`; `selectBgp_nonempty` / dominance; active in
     the main RIB via `step_main_blockP`, `mainRib_nonempty`, `isActive_mainRib`);
   - connectivity for each target, built as explicit chains (computing `connected` on the
     40-pod graph for 800 destinations is too slow);
   - the conclusion with `SystemCBGraph.eventuallyStable`, and `Reach.Requirement` from the
     edges' index-2 predicates.
3. Running `link_classes` on the 40-pod table: about 2 600 residual skeletons (65010:N tags
   and closures differ per link) times the labels — roughly 10–15k classes; at ~1 s of CPU
   per class on 16 cores, about 15–20 min if the hard classes are fixed.

## Cost of evaluating the 40-pod network

Evaluating `(tableOf [1,2,3,4] K40.network).links` and each link's residual with `#eval` in a
scratch file was stopped after more than 20 minutes without finishing. That is the first thing
`link_classes` does (`evalLinks`, through `evalExpr`). The model module is not precompiled, so
the interpreter builds the snapshot. A solution should evaluate the 40-pod network as few times
as possible (`smt.classes.check false`, and one `native_decide` that gathers all the structural
checks), and should expect long builds.

## Files

- `Regexes.lean` and `Defs.lean` build (`lake build experiments.fattree.runs.trial.Defs`).
- `Proto4.lean` is the 4-pod harness. It currently runs `link_classes` on 8 `dCA` links with
  `crush.timeout 120` and builds in about 30 s.
- 22:31 UTC: stopped. The theorem is not proved, and there is no `Solution.lean`.
