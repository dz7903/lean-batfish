# Notes — external_route_despite_failures (K4)

date: Fri Dec 25 12:20 UTC 2026 — start
date: Fri Dec 25 13:03 UTC 2026 — DONE: `./check.sh trial exits 4 ExternalRouteDespiteFailures`
passes (audit ok, comparator ok, uses `SystemCBGraph.eventuallyStable_chains`).

## Approach
A `SystemCBGraph` of the network (`Graph.lean`, `FatTree.Sol.G p S W`), concluded with
`SystemCBGraph.eventuallyStable_chains` (`Solution.lean`):
- Invariant `Inv p S i` (`Inv.lean`): every route for `p` in the main RIB and BGP RIB of router
  `i` is a (non-generated, routing) eBGP route whose communities, on the tested set `T` (tenant
  tags 1..8, `downTag`, `externalTag`, NO_EXPORT, NO_ADVERTISE), are exactly `prof S i` (tenants
  `S`, `externalTag`, and `downTag` unless `i` is a core), and whose AS path avoids `forb i`
  (the AS numbers of the routers of the same or a lower tier). `inv_update` (`InvUpdate.lean`).
- Predicates: `res` (main RIB resolves every neighbor's address; CB-root at every router) and
  `has` (a best path for `p`): CB-roots at the cores outside `W` (own `res`), CB-edges
  `has → has` over every link that a route of the sender's profile crosses (`linkLiveB`).
- Failures: `k = 1 - |W|` disjoint chains to every edge router (`chainsCheck`, computed for all
  72 lists of tenants and all 21 choices of `W`; certificates by `findChains`).

## Policies on arbitrary routes
`PolicyEval.lean`: a pure evaluator (`pCall`, ...) of the fragment of the policy language the
configurations use, given only which tested communities a route has (`mem`) and named prefix
list results (`pm`); `sound` proves the interpreter computes the same result and edits, for
every route; `total` gives no-failure. `Comms.lean`: membership in `CommunitySet.ofArray`
(qsort is a permutation). `Transfer.lean`: export/import of a route through a session.
`Defs.lean`: profiles, `linkPass`/`linkInvB`/`linkLiveB`/`wanB` computed with the evaluator.

## Findings
- `Network.stepCheck` is false: the cores' `FROM-WAN` tests a community list with several
  lines (`CommunitySetMatchExpr.acl`), which `callOk` does not accept. `StepOk.lean` re-proves
  `step_ok` with `POk` (callOk or totality of the pure evaluator).
- `Array.qsort`'s recursive parts are private to core (`Init.Data.Array.QSort.Basic`) and have no
  lemmas; `Comms.lean` defines a term elaborator `qsort_private%` that only names these existing
  private constants (`mkConstWithFreshMVarLevels`), it does not change the environment. Listed
  by `audit.sh` for reading by hand.
- Closed links (from the route maps): aggr0_1–core3 closed to tenants 2 and 7, aggr1_0–core1 and
  aggr2_0–core1 closed to tenant 7; with one failure the property still holds (checked).

## What remains
Nothing; no `sorry`, no axioms beyond the permitted ones.
