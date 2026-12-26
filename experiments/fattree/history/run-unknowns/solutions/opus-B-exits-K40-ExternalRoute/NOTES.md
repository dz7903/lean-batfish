# NOTES — FatTree.Exits.K40.external_route

- 2026-12-25 20:52 start.

## Approach (SystemCBGraph, index `conn | route`)
- Invariant `Inv v x`: every route for `p` in `main`/`bgp`/`bgpBest` is `Good` at the tier of `v`:
  BGP route, carries `externalTag`, is for exactly the tenants `S`, carries `downTag` iff below the
  cores, no NO_EXPORT/NO_ADVERTISE, AS path: WAN ASes (< 4200000000) or fabric ASes of a higher tier.
- `Q v conn`: the main RIB resolves the addresses of all of `v`'s BGP peers (root, no premises).
- `Q v route`: `v` selects a route for `p` that is in its main RIB. Roots at cores (own `conn`), edges
  `u → v` over sessions going one tier down that the policies open for `S` (own `conn`).
- Targets: `(e, route)` for edge routers; connectivity from a computed check (`edgeReached`).
- Policies: `Abs.lean` runs a route map knowing only some communities (`absExec`); `Defs.lean`
  computes on every session what export+import do to a route good at the sender (`linkRes`).
- `Comm.lean`: `CommunitySet.ofArray` keeps exactly the members (qsort is a permutation; the
  private `let rec`s of `Array.qsort` are reached by a small term elaborator `qsort_private%`,
  which only builds a constant).

## Status
- 21:09 Comm.lean proved (no sorry). Abs.lean, Defs.lean: definitions; checks evaluate (~6 s per
  tenant set in the interpreter).
- 21:25 Sound.lean proved: `sound` (the abstract run agrees with `exec/execAll/callPolicy/eval`).
  Checks `allOk` true for all tenant sets (12 min for 64 lists in the interpreter).
- Link.lean: `process_sound`, `preExport_facts`, `export_sound`, `import_none`, `import_sound` proved.
- 21:29 Link.lean: `link_good` (safety of a session) and `link_open` (progress over a session) proved.
- 21:31 Wan.lean: `fabric_not_permits` (External p passes FABRIC), `wan_good`, `wan_open` proved.
- 21:40 Struct.lean (computed router facts), Step.lean (`inv_update`: updates keep `Inv`, also
  when the step fails), Progress.lean (`conn_update`, `root_update`, `edge_update`, given that the
  step succeeds) proved.
- Finding: the library's `Network.stepCheck` is false here: `Policy.callOk` rejects community
  lists with several lines (`CommunitySetMatchExpr.acl`), used by the `BLOCK-*` lists. So
  `update_ok` cannot be used; the step's success must be proved another way (remaining).
- 21:46 Sound2.lean, Tot.lean: a policy that the fragment check `totCall` accepts never fails,
  whatever the route (`process_ok_tot`: `absExec` with everything known about the route decides it,
  then `sound2`). StepOk2.lean: `step_succeeds` (the library's `step_ok` redone with `polOk` =
  `callOk || totCall` for the policies a step runs). Graph.lean: the `SystemCBGraph` (`graph`)
  and `stable_of` (conclusion by `SystemCBGraph.eventuallyStable`). Tenants.lean: reduction of
  `S` to the 36 sets of `tenantSets`. Checks.lean: `netOk`, `stepsOk`, `allOk` by `native_decide`.
  Solution.lean assembled; building.
- 21:53 DONE. `./check.sh trial exits 40 ExternalRoute`: audit ok, comparator "Your solution is
  okay!" (Lean kernel accepts), and the theorem goes through
  `FatTree.Exits.K40.Sol.stable_of` → `LeanBatfish.Theory.SystemCBGraph.eventuallyStable`.
  Build of `Checks.lean` (three `native_decide`) takes about 90 s.

## Summary of the proof (no sorry, no axiom)
- `Solution.lean`: reduce `S` to one of `tenantSets` (`tenant_cases`, `allOk_congr`), then
  `stable_of` with `net_ok`, `steps_ok`, `all_ok` (computed) and `step_succeeds`.
- `stable_of` (Graph.lean) builds the `SystemCBGraph` `graph` and concludes with
  `SystemCBGraph.eventuallyStable`; targets `(edge router, route)`, connected by
  `connected_target` from the computed `edgeReached`. The requirement follows from `Inv`
  (`good_req`) and `Q route`.
- Verification conditions: `inv_update` (Step.lean), `conn_update`, `root_update`,
  `edge_update` (Progress.lean), each about one router's update; policies through
  `link_good`/`link_open`/`wan_good`/`wan_open` (Link.lean, Wan.lean), backed by the abstract
  run of route maps (`Abs.lean`, proved sound in `Sound.lean`).
- To read by hand: `Comm.lean` defines a term elaborator `qsort_private%` that only returns the
  constant of a private `let rec` of `Array.qsort` (and its equation), to prove that `qsort`
  permutes its input (`CommunitySet.ofArray` keeps its members). `Sound.lean` defines a `psimp`
  macro (a `simp only` set for the policy monad).
