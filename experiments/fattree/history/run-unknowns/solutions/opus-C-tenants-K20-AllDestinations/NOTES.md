# NOTES — FatTree.Tenants.K20.all_destinations

- date: Fri Dec 25 09:41 UTC 2026 (start)
- date: Fri Dec 25 10:06 UTC 2026 (analysis milestone: blockers found, see below)

## Status

**Not proved.** There is no `Solution.lean`. I did not write one with `sorry` in it, because it
would fail the audit and prove nothing. I think the theorem is **true** (evidence below). A proof
under the rules of this task (a CB-graph, symbolic `KeepsBlockP` interfaces, and link conditions
proved by the solver) runs into the obstacles listed under "Blockers". I could not get past them
within the budget.

## Evidence that the theorem holds

There is no Python in the environment, so the scripts are in node, in `tools/`:

- `tools/sim.js` parses the Cisco configurations. For each of the 200 destinations it lists every
  path along which the route is exported and imported: route maps run on the communities, with
  the loop check. Result: `bad 0`. Every edge router gets a route for every server subnet. Every
  route for a destination carries the same tenant tags, those of the origin edge: only edge
  exports set `65100:t`. Tenants 1 and 8 are never filtered.
- `tools/lp.js` reads the local preferences that import maps set. At every aggregation router,
  routes from edges get 150 or 200 and routes from cores get 100 or 120. Edges and cores keep
  100.
- `tools/sig.js` counts the different (export map, import map) shapes of the sessions: 528 in all,
  440 of them on edge→aggregation sessions (34 different tag sets on edge exports).

So the route of `edge<p>_<x>` reaches every edge along valley-free paths. Which route a router
selects does not matter for reachability:
- at an aggregation router of the origin pod, a route coming back down from a core contains the
  router's own AS, so the loop check rejects it;
- at the edge that originates the prefix, the routes the aggregation routers send back contain
  its own AS, so they are rejected too;
- elsewhere, all candidates carry the same tenant tags and the same DOWN status, so whichever is
  selected passes the same filters further on.

## The proof I planned

- `SystemCBGraph network.system (Quiet network) I {}` for each destination `D = serverSubnet p x`.
  - `Inv v := KeepsBlockP (· == D) (P v)`.
  - The interfaces `P v` would be generic, the same for every destination, written by tier: edge,
    aggregation, core. They would contain:
    - the DOWN status (65000:1);
    - lp ≥ 150 for non-DOWN routes and lp ≤ 120 for DOWN routes at aggregation routers;
    - weight 0, `originMechanism = learned`;
    - no NO_EXPORT and no NO_ADVERTISE (without this, delivery conditions are false);
    - a tag relation: `65100:t ∈ comms → network ∈ prefixes of edges tagging t`;
    - a network↔AS-path relation (origin pod and x digits), which the loop checks of the
      delivery conditions need.
  - The interfaces have to be generic: with one interface per destination, the 200 destinations
    times about 500 link classes makes over 100,000 solver calls.
- The converged predicates, for each router:
  - `conn`: the next hops of its neighbors resolve in its main RIB (a root);
  - at the origin edge, `main`: its connected route for D is in its main RIB (a root);
  - `sel`: it selects a route for D whose attributes satisfy the interface.
- CB-edges:
  - origin edge → the aggregation routers of its pod whose link is open for its tags;
  - those aggregation routers → the cores of their plane, and → the edges of their pod;
  - cores → the aggregation routers of the other pods;
  - those aggregation routers → their edges.
  At the origin pod's aggregation routers, the selection would use `Smt.Selection.Dominates`
  through local preference. Connectivity would be checked with `native_decide`.
- The link conditions would come from `LinkTable`s and `link_classes`:
  - one table for the invariant (`∀ z, o = some z → P v z`);
  - one for delivery (`∃ z, o = some z ∧ P v z`, `Err = False`). Its labels would give the closure
    set of the link, and the coordinates of the receiver (or of the sender, for edge uplinks)
    where the loop checks need them.

## Blockers found (with evidence)

1. **The library's step-success check fails.** `Network.stepCheck network = false`.
   - The check `csmOk` (`LeanBatfishLib/Lemmas/Policy/NoFailure.lean`) rejects
     `CommunitySetMatchExpr.acl` outright (`.acl _ => false`).
   - Batfish uses a `CommunitySetAcl` for every community list with several entries, for example
     `BLOCK-AGGR0_0` in `core7.cfg`, a list of 65000:1, 65100:3 and 65100:7.
   - 168 of the 500 routers fail `policiesOkB`. All 500 then fail `routerOkB`, because that check
     also looks at their neighbors.
   - So `update_ok` cannot be used. Without it, a CB-edge cannot conclude anything: a failed
     update keeps the old state. A proof would need its own version of `step_ok`. That means
     redoing `exportPairs_ok`, `exports_ok`, `bgpStep_ok` and `step_ok` with the export and
     import successes taken from a solver-proved "transfer never errors" table instead of
     `PoliciesOk`.
2. **The staged resolver behind `link_classes` cannot handle these lists.** In
   `LeanBatfishLib/Smt/Staged/Resolve.lean`, `rSetMatch` handles only `hasCommunity`, `not` and
   `reference`. A `#eval` shows that `resolveLink` is not `supported` on **575 of the 8000
   sessions** (the first ones: edge0_3→aggr0_1, core21→aggr0_2, edge0_9→aggr0_2, ...).
   - `link_classes` still puts those sessions in classes, and their conditions cannot be proved.
     With `Pre` asking for BGP attributes and `Post = True`, `Err = False`: 23 of the 24 classes
     of the first 40 sessions are proved in about 3 s. The class of edge0_3→aggr0_1 times out
     because of its unsupported construct.
   - The fallback (`set_option smt.staged false` + `link_vc`) on that session with
     `configAt snapshot u` configurations ran 30 s and failed: `simp` made no progress, then a
     kernel type mismatch. The configurations probably have to be rewritten to literal terms
     first (`Smt/Bridge.lean`, `config_eq_of_hostname`). That would be one slow solver call per
     unsupported session (575 of them).
3. **Solver behaviour.** A condition that is false makes `crush` time out (10 s) rather than
   report `sat`. That makes debugging slow.
   - Example: a delivery condition without "no NO_ADVERTISE / NO_EXPORT" in `Pre` timed out on
     the branch where pre-export drops the route.
   - With the right hypotheses, the regex and loop-check reasoning is fast. A direct test in
     `crush` proves "rendering ∈ `^420000310[0-9] 42000032[0-9][0-9]$` ⇒ it does not contain
     `4200000100`" instantly.
4. **Scale.**
   - With label `()`, the 8000 sessions fall into 838 classes; gathering them alone takes 28 s.
   - Labels for the loop checks and the edge uplinks would add several hundred classes.
   - On top of that comes the glue that turns link conditions into `edge_update`:
     `bgpCandidates_mem`, `resolvedIn`, `selectBgp_nonempty` and `selectBgp_dominant_of`,
     `exports_mem` with `isActive` in the new main RIB, and `step_blockP` with a `BlockRouterP`
     for each of the 500 routers.

## What remains

All of it:
- step success (blocker 1);
- solver conditions for the 575 unsupported sessions (blocker 2);
- the interfaces and their link tables;
- the per-router `BlockRouterP` and the redistribution conditions at the edges;
- the CB-graph for each destination, with its glue lemmas;
- the assembly over the 200 destinations.

The scratch experiments were run outside this folder (`/tmp/scratch`), with `lake env lean`.
