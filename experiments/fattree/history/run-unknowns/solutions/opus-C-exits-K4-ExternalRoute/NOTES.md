# NOTES — FatTree.Exits.K4.external_route

## Timeline
- 2026-12-25 08:22 UTC: start; read spec, rules, CB-graph and Smt libraries.
- 08:35: exploration done; plan below.

## Facts found
- Routers: aggr0_0..aggr3_1 = 0..7, core0..3 = 8..11, edge0_0..edge3_1 = 12..19; snapshot configs in same order.
- Closed links: aggr0_1–core3 (tenants 2,7), aggr1_0–core1 (7), aggr2_0–core1 (7). Every aggr keeps one open core.
- `Network.stepCheck` is false: the cores' `FROM-WAN` uses community-list ACLs (`INTERNAL`, `TENANTS`)
  which `callOk` (and the staged resolver) do not cover. ACL evaluation cannot fail, so updates do
  succeed, but the library's `update_ok` cannot be used as is.

## Plan
- Interfaces (predicates, via `KeepsBlockP` with block `(· == p)`): core routes = external tag, no DOWN,
  no NO_EXPORT/NO_ADVERTISE, tenant communities = `decide (t ∈ S)`, no aggr/edge AS on path;
  aggr = same with DOWN and no edge AS; edge = ext + DOWN + tenants.
- Tenants as 8 free Booleans in per-link solver VCs (`link_residual` + `staged_unfold`), one theorem per
  link (a LinkTable must be a constant, so `link_classes` cannot carry S).
- CB-graph (`SystemCBGraph`): per router predicates `conn` (next hops resolve) and `best`
  (a best route for p, active). Roots: conn everywhere, best at cores (own: conn). Edges: core→aggr
  over open links, aggr→edge.

## Progress
- 08:55: `StepOk2.lean` (narrowed no-failure proof) builds. `Links.lean` (64 per-link solver VCs,
  generated) builds in ~70 s. `Wan.lean`: WAN import VCs (no failure + delivery) for the 4 cores,
  via interpreter unrolling of the community ACLs (`CommunitySetMatchExpr.eval.eq_9`) + `crush`; builds.
- Remaining: fabric prefix-list lemma (External p → FABRIC does not permit p), invariant
  (`BlockRouterP` per router), roots/edges of the CB-graph, final assembly.
- 09:05: DONE. `./check.sh trial exits 4 ExternalRoute` passes (audit ok, comparator accepts, uses
  `SystemCBGraph.eventuallyStable`, axioms include `Crush.crushSorry`).

## Structure of the proof
- `Defs.lean`: configs/sessions, interfaces `CoreB/AggrB/EdgeB/TierB` (attribute predicates, 8 tenant Booleans).
- `Links.lean` (generated): 64 per-link triples by `link_residual` + `staged_unfold` (solver):
  `deliver_v_j` on core→aggr links open to all tenants and on aggr→edge links, `keep_v_j` elsewhere.
- `Wan.lean` (generated): WAN import at each core, never fails (`wan_ok_i`) and delivers a core-interface
  route for an external prefix in good order (`wan_deliver_i`), solver after unrolling the ACLs.
- `Dispatch.lean` (generated): `keepAll v j` case split to the link theorems.
- `StepOk2.lean`: update never fails, checking only the policies used (FROM-WAN fails `callOk`).
- `Facts.lean`: route-free facts by `native_decide` (structure, configs via the snapshot bridge, connected routes).
- `Inv.lean`: `BlockRouterP` for every router (`blockRouter`), InOrder → solver hypotheses, FABRIC lemma.
- `Steps.lean`: invariant update, update success, roots (`conn_update`, `core_update`), `edge_gen`.
- `Solution.lean`: the `SystemCBGraph` (roots: Qc everywhere, Qb at cores; 29 edges), connectivity by
  `native_decide`, requirement from the invariant + edge routers' Qb.
- Generators (node scripts) were kept outside the repo (/tmp/gen); their outputs are committed here.
