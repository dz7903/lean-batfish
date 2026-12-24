# NOTES — FatTree.Plain.K40.reach_despite_failures

- start: Tue Dec 22 21:33 UTC 2026
- 22:25: complete proof on the 4-pod tree (scratch instance), Graph.lean sorry-free
- 22:58: Solution builds; `./check.sh trial plain 40 ReachDespiteFailures` passes
  ("Your solution is okay!", CB-graph found: `SystemCBGraph.eventuallyStable_chains`, the proof
  uses the SMT solver)
- 23:02: clean rebuild of the trial modules + `check.sh` passes again (2 min 40 s in total)

## Status
**Proved**, no `sorry`. Axioms: propext, Classical.choice, Quot.sound, Crush.crushSorry and the
auxiliary axioms of `native_decide`.

## Files
- `Iface.lean` — roles of routers by hostname (origin `edge0_0`, `aggr0_*`, other `edge0_*`,
  cores, other `aggr*`, other `edge*`), their distance from the origin (0,1,2,2,3,4), and the
  **symbolic interfaces** `Iface ρ` (predicates on attributes): at the origin, empty AS path
  (length 0, rendering "") and no NO_EXPORT/NO_ADVERTISE; elsewhere a learned BGP route
  (`protocol = bgp`, not generated, weight 0, local-pref 100, origin mechanism learned), whose AS
  path contains the origin's AS (`containsAs … 4200000200`), is at least `dist ρ` long, and, when
  exactly that long, renders as a shortest path of the fat tree (`Role.shape`, a regex);
  `Short ρ`: length exactly `dist ρ`. The `LinkTable` (`table`): every link *keeps* the
  receiver's interface (and from the origin also for main-RIB routes, `keepMain`); on links one
  step away from the origin, a shortest route gets *through* (`through`) and what arrives is
  shortest, with the session's next hop and received-from (`deliver`).
- `Links40.lean` — `link_classes` on the 40-pod network: `keepVc` (keep/keepMain/deliver, z3),
  `throughVc` (through, cvc5 with timeout 60). z3 cannot refute the loop-check branch of
  `through`, cvc5 times out on the acceptance branch; hence the split into `through`/`deliver`.
- `Nets.lean` — folds (`localBest`, `evictSameSource`) keep a route of every network.
- `Graph.lean` — generic over a network built from a snapshot:
  - `Facts` (structural, by computation: indices, configurations = snapshot's via hostnames,
    `stepCheck`, no OSPF/IS-IS/statics/aggregates/external peers/add-path, sessions advertise
    inactive routes, connected route for each session's peer address, distinct peer addresses,
    base routes outside the block except at the origin, origin has its connected route);
  - the `SystemCBGraph` `graph`: invariant `KeepsBlockP block (Iface role)` (block = `dst`);
    predicates (indexed by `Nat`, so that `chainsOk` runs compiled): `iConn` (next hops of the
    router's sessions resolve in its main RIB), `iOrig` (origin's main RIB holds the connected
    route for `dst`), `iSel` (selects a BGP route for `dst`, and all its BGP routes for `dst` in
    main RIB and best paths are `Short`). Roots: `iConn` everywhere; `iOrig`, and `iSel` given
    `iOrig`, at the origin. Edges: `iSel` over every link one step away from the origin, given
    the receiver's `iConn`.
  - VCs: `inv_update` (`step_blockP` with `BlockRouterP` from the link VCs), `root_conn`,
    `root_orig`, `root_sel` (redistribution of the connected route is a candidate),
    `edge_sel` (the sender's best route goes through and arrives shortest; candidates fit the
    interface, those received from the sender are shortest, `selectBgp_dominant_of` with
    `dom_vc` proved by `dominates_vc` (solver); main RIB holds only best paths for `dst`).
  - `reach`: conclusion by `SystemCBGraph.eventuallyStable_chains` for targets = all edge
    routers' `iSel`, with chain certificates.
  - `originVc_of`: the origin's redistribution conditions from its policy.
- `Solution.lean` — instance for K40: `facts` (native_decide), `originVc` (the origin's
  redistribution policy unfolded on a symbolic route with `route_vc_prepare` + simp: this is
  redistribution, not a link), chain certificates written down (`chainsTo`: for `edge<p>_<x>`,
  chain i goes origin → `aggr0_i` → [`core<20i>` → `aggr<p>_i` →] target; pairwise link-disjoint,
  20 of them, checked by `chainsOk` with k = 19), and the theorem.

## Points to read against the rules
- `native_decide` checks: topology/configuration facts (`factsB`, including facts about the
  configured connected/local base routes of the routers, i.e. their interfaces), the origin's
  policy names, `chainsOk`, the `link_classes` coverage, one prefix-membership fact
  (`dst` in the network statement's prefix list). No check about routes that links carry.
- Every link condition (keep, through, deliver) is proved by the solver through `link_classes`;
  the selection dominance by `dominates_vc` (solver).
