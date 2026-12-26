# Notes — `FatTree.Tenants.K40.all_destinations`

## Status

**Unfinished: there is no solution.** `Solution.lean` is deliberately not written: I did not
find a proof that meets the rules (no `sorry`, CB-graph, every link condition by the solver).
`./check.sh trial tenants 40 AllDestinations` therefore fails ("no Solution.lean").

What exists and builds (no `sorry`):

| File | Content |
| --- | --- |
| `Generic.lean` | network-independent lemmas for the CB-graph: `inv_update_of` (the `inv_update` field from `BlockRouterP` of every router), `selects_of_received` (a delivered route with a resolvable next hop is selected: core of `edge_update`) |
| `Interfaces.lean` | the symbolic interfaces (one condition per link for **all** destinations, through solver atoms `Allowed t p`), labels computed from the residuals, `keepsTable`, and `deliverTable` (stated, *not provable as stated*, see blocker 3) |
| `StepOk2.lean` | `step_ok2`: a fat-tree router's update never fails, from `Ok (transfer …)` on each of its sessions (what a link condition with `Err = False` gives, `ok_of_triple_false`) instead of `Network.stepCheck` (false here, blocker 2); with `mem_exports` (every route a neighbor sends was exported by `exportRoute`) |
| `KeepsK4.lean` | `link_classes` proof, by the solver, of the keeps condition of every link of the 4-pod tree that the staged resolver supports (62 of 64 links) |
| `KeepsK40_1.lean`, `KeepsK40_2.lean`, `KeepsK40_3.lean`, `KeepsK40_00.lean`, `KeepsK40_01.lean`, `KeepsK40_02.lean` | the same for 40 pods: one module per kind of link (1 aggregation→edge, 2 aggregation→core, 3 core→aggregation) and the edge→aggregation links in three modules; together all 59384 supported links (see "Measurements") |
| `Probe.lean` | build probe: `native_decide` on the 40-pod network from this folder works (2 s) |
| `analysis/*.js` | Node.js scripts on the Cisco configs (simulation, class counts) |

Building the folder's modules (`lake build` of the `experiments` library picks them up) takes
about 26 minutes, nearly all of it in the six `KeepsK40_*` modules, which use up to ~30 GB of
memory each; none of them is needed by anything else.

In short: the symbolic interfaces are right. The solver proves them preserved on every link the
library's staged resolver supports, and one condition serves all 800 destinations. What stops
the proof is in "Blockers found": 4616 links that no library tactic handles (blocker 1, which
also blocks the step-never-fails facts, blocker 2), and delivery conditions that need to know
the receiver's AS (blocker 3).

## Timeline

- `date` at start: Fri Dec 25 10:54:59 UTC 2026
- 11:08 — explored library, spec, configs; simulation says the theorem is true; found blocker 1.
- 11:11 — `Generic.lean` builds.
- 11:20 — `KeepsK4.lean` builds: the interfaces are right (solver proves all supported links).
- 11:24 — delivery conditions fail on the AS-path loop check (blocker 3); stopped aiming at a
  complete proof; documenting and measuring K40.
- 11:29 — `StepOk2.lean` builds (Lean side of blocker 2). The theorems of `Generic` and `StepOk2` depend only on
  `propext`, `Classical.choice`, `Quot.sound`.
- 11:43–12:13 — one `link_classes` over all K40 links is killed (memory, twice); split by kind of
  link.
- 12:38 — the four kinds of K40 links proved (`lake env lean`); see "Measurements".
- 13:18 — all K40 keeps modules build through `lake build` (kind 0 split in three); audit ok.

## Is the theorem true? (evidence, not a proof)

`analysis/parse.js` parses the 2000 configs of `tenants/k40/configs` (route maps, community
lists, neighbors) and `analysis/reach.js` propagates each edge router's subnet through the route
maps (only communities matter: no policy of the fabric matches a prefix or an AS path). Result:
`bad 0 of 800`: every one of the 800 subnets reaches all 800 edge routers. I found no reason to
think the theorem false. Facts read off the configurations (`analysis/lp.js`, `analysis/cls.js`):

- only edge routers add tenant communities (`65100:t`), on their uplinks; aggregation and core
  routers add `65010:*` only;
- every down link (core→aggr, aggr→edge) adds `65000:1` (DOWN), on export or import; every up
  link refuses DOWN, on export or import;
- aggregation routers set local preference 150/200 on routes from edges and 100/120 on routes
  from cores; weight is never set;
- so for a destination `d = 10.p.x.0/24` with tenant set `T`, every route for `d` anywhere
  carries exactly the tenant communities `T`, and the routes are valley-free:
  `edge(p,x) → aggr(p,i) → {edges of pod p}`, and `aggr(p,i) → core c → aggr(q,i) → edges of pod q`.

## Intended proof (CB-graph + symbolic interfaces)

One `SystemCBGraph` per destination `d`, `I` = {`conn`, `route`}, concluded with
`SystemCBGraph.eventuallyStable` (targets: every edge router, `route`).

- **Invariant** `KeepsBlockP (· == d) (P v)`, kept by `Generic.inv_update_of`. Interfaces on
  routes for `d` (in `Interfaces.lean`):
  - all routers: `TOkA`: for each tenant `t`, `65100:t ∈ comms → Allowed t r.network`, where
    `Allowed t p := t ∈ tenantsOf p` is an **atom for the solver**. So one link condition serves
    the 800 destinations; tested on K4 (`KeepsK4.lean`).
  - edge `w`: DOWN, or the edge's own tenants (a literal of its export map, carried by the label,
    which does not split classes) are allowed for the prefix;
  - aggregation: `weight = 0 ∧ ((¬DOWN ∧ lp ≥ 150) ∨ (DOWN ∧ lp ≤ 120))`;
  - core: `¬DOWN`.
  - non-BGP routes for `d` only at `edge(p,x)` (base routes; structural check), origination at
    `edge(p,x)` by `route_vc`, elsewhere `Smt.redistribute_bgp`.
- **Converged predicates**: `conn v`: the next hops of `v`'s sessions resolve in its main RIB
  (CB-root at every router, from its connected routes); `route v`: `v.bgpBest` has a route for
  `d`, without DOWN at `edge(p,x)` and the aggregation routers of pod `p` (`Smt.Dominates`: the
  local-preference split above makes the up route win; at `edge(p,x)` the origination).
- **CB-edges** along the open links of the valley-free paths, with `own = [conn]`; the delivery
  conditions by `link_classes`; `Generic.selects_of_received` turns a delivered route into a
  selected one. Connectivity per destination by a chain certificate.

## Blockers found

1. **Multi-line community lists are not supported by the staged resolver.** A Cisco
   `ip community-list standard BLOCK-X` with two or more lines (DOWN plus tenants) is decoded as
   `CommunitySetMatchExpr.acl`. `Staged.rSetMatch` handles only `hasCommunity` (of a single
   community), `not` and `reference`, so `resolveLink` gives `Tree.unsupported` for the whole
   policy, and the class condition reduces to `False` on its failing branch (it shows as a solver
   *timeout*, e.g. K4 links `aggr1_0 → core0`, `core3 → aggr1_1`). **4616 of the 64000 directed
   links of K40** use such a list (`analysis/acl.js`). The other tactics (`link_vc`, `route_vc`)
   need the configurations *and the session* as literal terms; sessions exist only in the built
   network, which the kernel cannot evaluate, and a session literal holds the whole BGP process
   (all neighbors): about 10–20 KB each, so 4616 of them is not practical. Rewriting the lists
   into supported syntax is not possible either (`rSetMatch` has no disjunction), short of a
   statement-level rewrite of the policies plus a congruence proof over the policy interpreter.
   *Untested way forward*: per-link `route_vc` on `transfer (configAt snapshot u)
   (configAt snapshot v) s r`, after rewriting the few session fields the transfer reads
   (`localAs`, `remoteIp`, `isEbgp`, policies' names, admin, …) with equations checked by one
   `native_decide` against a generated table, so that only the configurations (literal in the
   snapshot) remain; per-link conditions can then also state the receiver's AS (blocker 3). Tested on
   the K4 link `aggr1_0 → core0` with a literal session (checked by `native_decide`): the session
   literal is accepted, but `link_vc_prepare` stops on `CommunitySetMatchExpr.eval … (.acl …)`,
   whose equation is not in `transfer_simp` (only `eq_2`, `eq_8`); a copy of the pipeline with that
   equation and the loop unrolling would be needed.
2. **`Network.stepCheck` is false** (K4 and K40): `Policy.csmOk` rejects `.acl` too, so
   `routerOkB` fails for the routers that use those lists, and `update_ok` cannot show that their
   updates never fail (which every CB-root and CB-edge needs). `StepOk2.step_ok2` replaces
   `step_ok` with the never-fail facts of each session (`Ok (transfer …)`, from link triples with
   `Err = False`), but for the links of blocker 1 those facts are again out of reach.
3. **Delivery conditions and the AS-path loop check.** `link_classes` states a link's condition
   with `Pre`/`Post` that depend only on the label (and the sender's address). A delivery
   condition must exclude that the receiver drops the route because its own AS is on the path
   (`Bgp.AsPath.containsAs path localAs`), but the receiver's AS is an abstracted identifier of
   the class, and whether it can be on the path depends on the destination: an aggregation router
   of pod `p` must deliver `[A_e]` to the edges of pod `p` other than `e`, a core must deliver
   `[A_{p,i}, A_e]` to the aggregation routers of the other pods. A label-free precondition cannot
   say "the path avoids the receiver's AS"; labels with the receiver's pod (and, for the edges of
   the destination's own pod, the receiver itself) work in principle but split the classes:
   `analysis/cls2.js` counts ~7.7k classes with pod labels and ~26k with receiver labels (at
   ~5 s of solver time per class on K4). The delivery VCs also need `no-export`/`no-advertise`
   absent from the interfaces (easy to add, links do not add them).
4. Size: the rest (step-ok replacement, `BlockRouterP` for 2000 routers, origination VCs at the
   800 edge routers, selection lemmas, 800 × 800 connectivity certificates) is large but
   straightforward with the library once 1–3 are solved.

## Measurements

- K4 keeps (`KeepsK4.lean`): 62 links in 33 classes; proofs 8.4 s wall (16 cores).
- K40: `link_classes` with a `Unit` label did not finish its class gathering in 13 minutes
  (linear search of classes per label in `gatherClasses`, 64000 links); with the labels of
  `Interfaces.lean` (fewer classes per label) — see the line below.
- `KeepsK40.lean`, first run (`lake env lean`, all threads, `crush.timeout 60`): killed (exit 137,
  most likely out of memory: it was at 22 GB with solver processes at 11:33) after 17 min 43 s,
  before printing anything. Second run with `--threads=6`: also killed, after 14 min (36 GB at
  10 min).
- Split by kind of link (`keepsTableOf`, modules `KeepsK40_<kind>.lean`, run with
  `lake env lean --tstack=4194304`):
  - kind 2, aggregation → core: 14722 links in 23 classes, 1 min 36 s in all;
  - kind 1, aggregation → edge: 15255 links in 16 classes, 2 min 6 s;
  - kind 3, core → aggregation: 15543 links in 367 classes, proofs 106 s; the first run hit
    `maxRecDepth` in the conclusion (rerun with `maxRecDepth 100000`: proved, 7 min 7 s in all);
  - kind 0, edge → aggregation: 13864 links in 2015 classes, proofs 748 s, 18 min 53 s in all.
  So **the keeps condition of all 59384 supported links of K40 is proved by the solver**, with one
  condition per class serving all 800 destinations.
- Through `lake build` (no `--tstack`): kind 2 in 17 s, kind 1 in 15 s, kind 3 in 2 min 30 s; kind 0
  in one module was killed (exit 137, memory) after 10 min 36 s, so it is split in three modules by
  receiver modulo 3 (`keepsTableChunk`, `KeepsK40_00/01/02.lean`): `KeepsK40_00` 7 min 20 s;
  `KeepsK40_01` 7 min 49 s, `KeepsK40_02` 7 min 5 s (kinds 1, 2, 3 rebuilt after: 15 s, 17 s, 2 min 51 s).
  Their theorems depend on `propext`, `Classical.choice`, `Quot.sound`, `Crush.crushSorry` and the
  `native_decide` axiom of `LinkTable.covered`.
  (The other 4616 links are those of blocker 1.)

## What remains

Blockers 1–3 first (they decide whether a symbolic CB-graph proof of this statement is possible
with the library as it is), then the parts listed in "Intended proof".
