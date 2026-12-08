# Experiment plan: does the theory help agents prove properties of fat trees as they grow?

Status (2026-11-30): networks, specification, validation (§3, §4), the theory for arm B and
reference proofs of R and RF (§5), and the harness (§7) are done. The experiment runs on the
LeanBatfish models of the configurations (SMT is deferred to a later experiment). Pilot (P1):
three of four trials ran, all accepted in about 11 minutes each (A and B on R, B on RF, at 4
pods); the fourth was dropped. Then `Methods/` was withdrawn from both arms (§3.4) and V and VF
deferred: the main runs (P2) are R and RF at 4, 12 and 20 pods, 12 trials. Run 2026-11-30
12:56 to 16:22 EST: all 12 accepted. V and VF, the other 12 trials, run 2026-12-01 02:41 to
06:20 EST on the same images: all accepted (§7, P2). All 24 cells are done. Amendment
(2026-12-06): a fourth size, 40 pods, to see whether the proof strategy moves from
`native_decide` to more manual proofs as the network grows. R and RF ran, both arms: all four
accepted, and no agent left `native_decide` (§7, P2b). V and VF were not run at 40 pods.

## 1. Objective

The CB-Ver paper evaluates its method on synthetic fat trees of growing size (benchmarks
`reach<k>`, `vf<k>`, `hijack<k>`). This experiment asks the question of the Internet2
experiment (`experiments/internet2/plan.md`) on those fat trees: does the CB-graph theory,
given to an LLM agent as a Lean library, help the agent prove eventually stable properties,
and does its help grow with the size of the network?

It differs from the paper's benchmarks in four ways:

- **Full semantics.** The properties are stated against the LeanBatfish semantics of Cisco
  IOS configurations as Batfish models them (every prefix, BGP's whole decision process,
  next-hop resolution, policies), not against an abstract one-route-per-node model.
- **One network per size, with richer policies.** The paper used a different configuration
  per property, with one-line policies. Here each size has one configuration whose policies
  do several things that real fabrics do (§3.2), and all properties are about it. The
  policies do not change whether the properties hold.
- **True valley-freedom.** The paper's ValleyFree asked only that routers with an up-only path
  to the destination select no route tagged as having gone down. Here it asks that every
  selected route's path, read from the AS path, climbs the tiers and then descends.
- **Fault tolerance.** Two of the properties must hold when any `k/2 - 1` links fail, a bound
  that is tight (§3.3). Arm B's theory decides the connectivity this needs by computation
  (§5).

## 2. Research questions

- **RQ1.** For each property and size, does access to the theory raise the rate of accepted
  proofs within a fixed budget?
- **RQ2 (scalability).** How do the success rate and the cost (wall time, tokens, proof size,
  checking time) of each arm grow from 4 to 12 to 20 pods? The hypothesis is that arm B's
  cost grows more slowly: a CB-graph proof has one local obligation per router and a
  connectivity check by computation, while a proof from the specification alone must build
  an equivalent argument, by hand, over all routers.
- **RQ3 (fault tolerance).** Do agents without the theory manage the quantification over
  failure sets? At 20 pods there are about 10^27 sets of 9 links among 4,000, so enumeration
  is out of reach and an argument about disjoint paths is needed.
- **RQ4 (qualitative).** How do agents decompose these proofs; do proofs for one size carry
  over to the next?

## 3. Materials

### 3.1 Networks

`generate.py K` writes the configurations of the fat tree with `K` pods into
`spec/k<K>/configs/`. Topology, names, AS numbers and addresses are in `spec/README.md`. The
sizes are those the user chose:

| `k` | Routers | Links | Prefixes | Lean model build | `viModel.json` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 20 | 32 | 28 | 3 s | 0.8 MB |
| 12 | 180 | 864 | 252 | 13 s | 14 MB |
| 20 | 500 | 4,000 | 700 | 340 s | 59 MB |
| 40 | 2,000 | 32,000 | 2,800 | 308 s | 430 MB |

40 pods is the largest size the addressing allows (the links' /31s fill 100.64.0.0/16). Its model
is compiled without the compiler's extraction of closed subterms (`compiler.extract_closed`),
which had not finished after 15 minutes; the build then takes 5 minutes and 13.5 GB of memory.
Its export's large files (`viModel.json` and the edge files) are git-ignored and recorded by
`spec/k40/export/SHA256SUMS`; `harness/workspace.sh` copies them into the workspaces.
Building the network from the snapshot (`Network.build`) used to search the routers by name for
every edge, which took 208 s at 40 pods (9 s at 20); it now uses hash maps and takes 6 s, with
identical results (the dynamics' differential tests give the same rows before and after).

Every router runs eBGP in its own 4-byte private AS (RFC 7938), so an AS path names the routers
a route passed through. The destination of all properties is `edge0_0`'s server subnet
10.0.0.0/24, as in the paper (destination `edge0_0`).

### 3.2 Policies

The policies are in the configurations, with comments. Communities: `65000:1` DOWN (the route
went down a link), `65001:<pod>` (pod of origin), `65002:1` server subnet, `65002:2` loopback.

| Router | Session | Policy | Role |
| --- | --- | --- | --- |
| edge | to aggregation | send only its own server subnet and loopback, tagged with its pod and kind | origin, no transit |
| edge | from aggregation | drop bogons and its own prefixes | hygiene |
| aggregation | from edge `x` | drop DOWN; accept only `x`'s two prefixes; local preference 200 | valley guard, origin validation, prefer routes from below (Gao–Rexford) |
| aggregation | to edge | tag DOWN | valley guard |
| aggregation | from core | drop routes whose AS path has an AS of its own pod; drop bogons; local preference 100 | pod-loop prevention, hygiene |
| aggregation | to core | drop DOWN | valley guard |
| `aggr0_1` | all exports | prepend its AS three times | drained for maintenance |
| core | from aggregation | drop DOWN; drop bogons; accept only fabric prefixes (`10.0.0.0/8` /24s, `172.16.0.0/16` /32s) | valley guard, hygiene |
| core | to aggregation | tag DOWN | valley guard |

Why none of them breaks a property: the destination is announced only by `edge0_0`, whose
announcement passes every origin filter on its way up; the pod-loop filter refuses only routes
that came back into pod 0, which no valley-free path does (core `c` reaches only aggregation
router `c / (k/2)` of each pod); local preference prefers routes from below, which for the
destination exist only in pod 0; the drained router lengthens paths but cuts none. The drain
sits on `aggr0_1`, on the destination's side, so that proofs cannot assume shortest paths.

The DOWN tag is the valley guard. Without it, the converged state with no failure happens to
be valley-free anyway (shortest paths in a fat tree are), but single link failures produce
valley routes (§4). So V needs the guard only through the transient states, while VF needs
it outright.

### 3.3 Properties

Requirements in `spec/Properties/<Name>.lean`, theorems in `spec/Challenges/K<k>/<Name>.lean`
(12 challenges).

| | Name | Form | Requirement |
| --- | --- | --- | --- |
| R | `Reach` | `EventuallyStable` | every router selects a BGP route for the destination |
| V | `ValleyFree` | `EventuallyStable` | every router selects a route for the destination, and every route it selects is valley-free |
| RF | `ReachDespiteFailures` | `EventuallyStableExcept (bothWays F)` for every set `F` of ≤ `k/2 - 1` links | every edge router selects a route for the destination |
| VF | `ValleyFreeDespiteFailures` | as RF | every edge router selects a route, and every route any router selects is valley-free |

Choices:

- **Valley-free** (`FatTree.ValleyFree`): the tiers along the route's path, from the origin
  through the ASes of its AS path to the selecting router, are first non-decreasing and then
  non-increasing (`UpThenDown`). Prepended ASes repeat a tier, which this allows. An AS that is
  not a router of the network makes a route not valley-free. V includes reachability, as the
  paper's ValleyFree did, so it is not satisfied by routers that select nothing.
- **Failures** are links whose reads may be stale forever, in both directions
  (`Schedule.FairExcept`, now a definition in `LeanBatfish/Theory/Schedule.lean`, and
  `System.EventuallyStableExcept`). This covers links down from the start (reads stay at the
  empty initial tables) and links that flap. It is the paper's failure model and the one the
  CB-graph theory's fault-tolerance theorem uses. Internet2's F1 instead built a separate
  network per failure set (interfaces inactive in the snapshot); with about 10^27 failure sets
  that would make each set a different system, and no single CB-graph could cover them.
- **Bound** `k/2 - 1` (1, 5, 9): `edge0_0` has `k/2` uplinks, so `k/2` failures can cut it off;
  every other edge router has `k/2` link-disjoint valley-free paths to it (through each
  aggregation router `i` of pod 0, one core of group `i`, and aggregation router `i` of its own
  pod), so `k/2 - 1` cannot.
- **Edge routers only** for reachability under failures: aggregation routers and cores can be
  cut off by fewer failures, because every valley-free path to `aggr0_i` goes through its own
  link to `edge0_0`. Servers are behind edge routers. Valley-freedom is still required of every
  router.

### 3.4 Arms

As requested: arm A gets the specification, with the facts proved about the definitions
(`LeanBatfishLib/Lemmas/`, as Internet2's lemma arm had); arm B also gets the theory, including
the connectivity check by computation.

| | Arm A | Arm B |
| --- | --- | --- |
| `LeanBatfish/` (definitions only) | yes, without `Theory/Protocol` and `Theory/SystemProtocol` | yes |
| `experiments/fattree/spec/` (configs, tracked export, models, vocabulary, properties, challenges, README) | yes | yes |
| `LeanBatfishLib/Lemmas/` (policies, BGP and IS-IS routing, forwarding, one router's update, runs) | yes, without `Theory/Protocol` and `Theory/SystemProtocol` | yes |
| `LeanBatfishLib/CBGraph/` (CB-graphs, disjoint chains, CB-graphs over systems) | no | yes |
| `LeanBatfishLib/Methods/` (block sets, confinement, algebras) | no | no (yes in the pilot) |

Arm A runs in isolation and learns nothing of CB-graphs or of how connectivity bears on
eventual stability: its image holds no file that mentions them (`LeanBatfish/Theory/Protocol`
cites CB-Ver, `SystemProtocol` and the lemmas about both exist for the CB-graphs; no challenge
uses them; the other lemmas are facts about BGP, policies, forwarding and runs), and its
prompt describes the model, the lemmas and the task only. The specification states the properties and the
number of failed links, and says nothing of how to prove them; in particular RF's
documentation no longer explains the bound by `edge0_0`'s uplinks. Both arms' prompts describe
`LeanBatfishLib/Lemmas/` in the same words; arm B's adds one paragraph naming `CBGraph/`, whose
documentation explains the method. After the pilot, `Methods/` was withdrawn from both arms, so
that the arms differ by the CB-graph theory alone (arm A had all of `Lemmas/Model/Blocks`, the
step of the block-set invariant, and in the pilot rebuilt the rest of `BlockSets` in minutes);
the lemmas' remarks pointing to `Methods/` are removed from the workspaces. Neither arm gets this plan, `generate.py`, `validation/`, `reference/`, the harness, or
Batfish's answers for the networks (git-ignored; workspaces are built from the committed
repository).

Internet2's second turn compared `Lemmas/` (its arm B) with all of `LeanBatfishLib` (its arm C);
the arms here are the same two, without the protocol lemmas in arm A.

Checking is as in the Internet2 experiment: `comparator` against the challenge module, with
`native_decide` permitted (`Lean.ofReduceBool`, `Lean.trustCompiler`) and the audit of
`implemented_by`, `extern`, `csimp` and `unsafe`.

## 4. Validation (done)

- **Batfish.** All three snapshots parse with no issues; every session is established (64,
  1,728 and 8,000).
- **Simulator.** LeanBatfish's simulator gives the same RIBs, FIBs and BGP RIBs as Batfish at
  4 pods (620 routes, 484 BGP routes), 12 pods and 20 pods (284,300 routes, 268,100 BGP
  routes) (`tools/difftest.py fattree`).
- **Dynamics.** Batfish's converged state is a stable state of the declarative dynamics at 4,
  12 and 20 pods (`difftest.py --stable`). Run on its own, the dynamics reaches another stable
  state at 4 pods: equal-length paths are tied, and Batfish breaks the tie by arrival order.
  The properties hold of both.
- **Sampling** (`validation/Main.lean`, `lake exe fattree-validate <export> <samples>
  <random sets>`). For each failure set (none; adversarial sets around `edge0_0`, around the
  farthest edge router and around `aggr0_0`; at 4 pods every single link; random sets), a
  synchronous run with the links down from the start, and random asynchronous runs (random
  routers update, delays up to 3 steps over working links, any old state or empty tables over
  failed links) each followed by synchronous steps to a fixed point. The requirements are
  checked at each final state. The sampler runs the declarative update itself, recomputing
  every router's tables from scratch each round, so a run takes about 80 s at 12 pods and
  10 minutes at 20 pods (one core).

  | `k` | Failure sets | Runs | Violations | `k/2` failures break RF |
  | ---: | ---: | ---: | ---: | --- |
  | 4 | 56 | 616 | 0 | yes |
  | 12 | 14 | 42 | 0 | yes |
  | 20 | 7 | 7 (synchronous only) | 0 | yes |

- **40 pods** (2026-12-06). Batfish parses the configurations with no issue, and all 64,000
  sessions are established. Full answers would take gigabytes, so the simulator is compared with
  Batfish on the destination only (`validation/destination.py`, using `lean-batfish-sim answer
  --network`): 2,000 rows each of routes, BGP RIB and FIB, all equal (the simulator takes 33
  minutes and 23 GB). The reference proofs of R and RF hold at 40 pods (§5), which settles those
  two properties outright. Not done at this size: the stability check of the dynamics (stopped
  after an hour at 17 GB) and sampling (a synchronous run would take hours).

- **The checks have teeth.** With the DOWN filters removed (a mutant of the 4-pod network),
  V still holds with no failure, but VF fails for 5 of 41 failure sets (for example with
  `aggr0_0`–`core1` down, `core1` selects a valley route).

## 5. Theory for arm B

In `LeanBatfishLib/CBGraph/` on `main` (commit `1e119e4`, merged into this branch): indexed
CB-graphs (`Indexed`), with two generalizations: `rest_merge` covers only the links merged
before the edge's link (`(nbrs v).erase src`), and roots have a `rootRest` like edges (the
paper's form: `rootRest r = Q r.router r.concl`).

- **Disjoint chains** (`CBGraph/Chains.lean`): Menger's easy direction.
  `chainsOk R E k v i cs` checks `k + 1` chains of CB-edges from free roots to `(v, i)`, pairwise
  link-disjoint up to direction, in time linear in the certificate; `connected_of_chainsOk`
  proves the predicate connected when the failed links are, up to direction, among any `k`
  links between distinct routers (so `bothWays F` with `F.length ≤ k`). `findChains` (greedy
  BFS, hash maps, untrusted) finds certificates. `decide` checks a given certificate in the
  kernel at 4 pods; `native_decide` finds and checks all edge routers' certificates at 20 pods
  in a few seconds. `Search.make` indexes the CB-graph once (free predicates, usable edges by
  premise) for the searches of all targets.
- **Any system as a protocol** (`LeanBatfish/Theory/SystemProtocol.lean`,
  `Lemmas/Theory/SystemProtocol.lean`): `System.toProtocol` keeps the state heard from each
  router in a slot and recomputes the update after each merge; merges commute
  (`toProtocol_commutes`), its update is the system's (`toProtocol_update`), its runs are the
  system's (`toProtocol_run`), and eventual stability transfers back.
- **Verification conditions on the update** (`CBGraph/System.lean`):
  `SystemCBGraph` states the invariant, root and edge conditions on `S.update` (one router, or
  one link plus the router's own state, whatever it reads of the others within the invariant),
  builds the indexed CB-graph on `S.toProtocol`, and gives `eventuallyStable`,
  `eventuallyStableExcept` and `eventuallyStable_chains` for `S` itself.

Library change needed by the fat trees: `callOk` (`Lemmas/Policy/NoFailure.lean`) now accepts
Cisco AS-path access lists (`LegacyMatchAsPath`) whose regexes parse; the pod-loop filter uses
one.

**Reference proofs of R and RF** (`reference/Reach/`, `reference/K<k>/Reach.lean`): one proof
for every fat tree, from checks decided by `native_decide`. Invariant: block sets for the
destination (`Network.blockSets`) and usable routes. Predicates: `conn` (neighbors' addresses
resolve), `orig` (the origin's connected route is in its main RIB), `reach` (a selected route
for the destination that the router advertises). Roots: `conn` everywhere, `orig` and `reach`
at `edge0_0`. Edges: `reach` over every link on which each route of the sender's block set gets
through (`linkOk`). RF: `k/2` disjoint chains to every edge router. All the checks of one size
are one `native_decide` (`allChecks`), so the block sets and the CB-graph are computed once.

Build times of `reference/K<k>/Reach.lean`, one core (Apple M4), the model already built:

| pods | routers | time | model build (`spec/k<k>/Model.lean`) |
|---|---|---|---|
| 4 | 20 | 0.6 s | seconds |
| 12 | 180 | 1.3 s | 13 s |
| 20 | 500 | 5.2 s | 5 min 19 s |
| 40 | 2,000 | 70 s | 5 min 8 s |

The CB-Ver paper verifies its four properties on a 2000-node fat tree "within 20 minutes" on 16
CPUs, and checks fault-tolerance connectivity in "less than 20 seconds".

These times need native code. `native_decide` runs definitions of the module being checked, and of
modules that are not precompiled, in Lean's IR interpreter, which was 60–700 times slower here
(first builds: 4 s, 5 min 49 s, and more than an hour at 20 pods). `LeanBatfish`, `LeanBatfishLib`
and `FatTreeCompiled` (the specification without the models, and `reference/Reach/`) are
therefore built with `precompileModules` (in the workspaces: `LeanBatfish`, `LeanBatfishLib`
and `FatTreeSpec`, the vocabulary and the requirements; an agent's own modules are
interpreted, in both arms alike); the models are not (compiling them to C is not needed:
the interpreter builds the network value once, in about 2 s at 20 pods). Two algorithmic fixes
mattered as much: `certsOk` built the CB-graph once per target, and the chain search scanned
every CB-root for every edge in every round.

To do: V and VF (an invariant on AS paths: the block sets give it by computation), the harness.

## 6. Design

Arm (A, B) × property (R, V, RF, VF) × size (4, 12, 20): 24 cells. As in Internet2's second
turn, one trial per cell first (Opus), more if the pilot shows variance worth measuring.
Budget per trial as in Internet2 (§7 there), scaled by size after the pilot.

## 7. Procedure

1. **P0, preparation.** Networks, exports, models, specification, validation: done. Theory of
   §5 and its tests; reference proofs; RF/VF validation at 12 and 20 pods completed.
2. **Harness** (`harness/`, done; usage in `harness/README.md`), adapted from Internet2's:
   per-arm workspaces from the committed repository, images with the models prebuilt, the
   allowlist proxy, `prompt.py`, `run_trial.py` (budget: 3 hours and 40M tokens by default,
   as in Internet2), `run_all.py`, `summarize.py`. Grading: `check.sh` (audit, then
   `comparator` against `spec/Challenges/K<k>/<Name>.lean`), in a fresh container without
   network.
   Before the pilot, `harness/selfcheck.sh 4 20`: both images reject an unfilled challenge;
   arm B's accepts the reference proofs of R and RF at 4 and 20 pods (this also times
   `comparator` on the 20-pod model); only `api.anthropic.com` is reachable.
   Done 2026-11-30 on commit `963cb1e` (arm A with `Lemmas/`): images `lean-batfish/ft-arm-a`
   and `ft-arm-b` (5 GB each; the 20-pod model takes 6.5 to 7 minutes to build in them), all
   eleven checks passed, each on positive evidence (the rejection message, the proxy's refusal). The unfilled challenge is rejected by the audit (`sorry`) and by `comparator` alone
   (`sorryAx`); grading the reference proofs takes 14 s at 4 pods and 42 to 44 s at 20 pods.
3. **P1, pilot.** R and RF at 4 pods, both arms (`run_all.py --pilot`, ids `pilot-…`, not
   counted).
   Run 2026-11-30 on images built at `963cb1e` (kept as `lean-batfish/ft-arm-a:pilot`,
   `ft-arm-b:pilot`), 3 hours and 40M tokens per trial:

   | trial | accepted | agent time | cost |
   | --- | --- | --- | --- |
   | B, R | yes | 669 s | $4.56 |
   | A, R | yes | 638 s | $4.56 |
   | B, RF | yes | 658 s | $4.63 |
   | A, RF | not run | | |

   The runner was killed 30 minutes in (the limit of the agent tool that started it on
   background commands) while B's RF trial was running; that trial finished in its container
   and was collected and graded afterwards. A's RF trial was not run: the main runs cover it.
   Arm A built the argument the theory gives (an eventually-always lemma, layers outward from
   the origin, block sets by its own saturation); arm B used `SystemCBGraph` and, for RF,
   the disjoint chains.
   Images rebuilt at `9a9166a` (no `Methods/`); `selfcheck.sh 4 12 20` passed, 13 checks: the
   reference proofs, which now bring their own copy of `BlockSets` (interpreted), are accepted
   in 15 s, 17 s and 44 to 46 s at 4, 12 and 20 pods.
   For 40 pods (2026-12-06): images rebuilt at `7c2be17` (6.8 GB each; the images of the 24
   trials before are saved as `harness/build/images/ft-arm-{a,b}-k20.tar` and the pilot's as
   `ft-arm-{a,b}-pilot.tar`, for `docker load`). The prompt now names four fat trees (4, 12, 20
   and 40 pods); nothing else in it changed. `selfcheck.sh 4 40` passed: the reference proofs
   of R and RF are accepted at 40 pods in 19 minutes each, nearly all of it the interpreted
   `native_decide` (44 s at 20 pods).
4. **P2, main runs**, R and RF only for now (`run_all.py --properties R,RF`), smallest size first; a cell at a larger size is skipped when both arms
   failed it at the smaller one.
   Results (one Opus trial per cell, 3 hours and 40M tokens each; agent time, output tokens,
   lines of the solution):

   | k | property | arm A | arm B |
   | ---: | --- | --- | --- |
   | 4 | R | 12.1 min, 72K, 786 | 11.1 min, 65K, 705 |
   | 4 | RF | 15.1 min, 84K, 957 | 13.7 min, 85K, 848 |
   | 12 | R | 17.7 min, 97K, 873 | 17.5 min, 87K, 812 |
   | 12 | RF | 18.6 min, 101K, 961 | 15.5 min, 82K, 797 |
   | 20 | R | 26.8 min, 97K, 779 | 13.8 min, 78K, 790 |
   | 20 | RF | 17.7 min, 89K, 1116 | 22.3 min, 77K, 781 |

   Every trial was accepted, grading took 14 to 24 s. Arm B used `SystemCBGraph` in every trial
   and the disjoint chains for RF. Arm A rebuilt the same argument each time: block sets by its
   own saturation, a lemma that a router's predicate holds eventually always once its inputs'
   do, induction outward from `edge0_0`, and for RF `k/2` link-disjoint paths from `edge0_0` to
   each edge router with a counting argument (at 20 pods, a generic theorem instantiated by one
   `native_decide` that takes about 105 s in the interpreter). Arm B was ahead in output tokens
   at every size but 4 pods RF; in time only at 20 pods R clearly (2×), and behind at 20 pods RF.
   One trial per cell does not separate the arms.

   V and VF (same images and budget; agent time, model time, tool time, output tokens, lines):

   | k | property | arm A | arm B |
   | ---: | --- | --- | --- |
   | 4 | V | 13.6, 12.8, 0.8 min, 82K, 818 | 11.4, 10.5, 0.8 min, 70K, 876 |
   | 4 | VF | 13.7, 12.7, 1.1 min, 81K, 978 | 12.1, 11.2, 0.9 min, 74K, 735 |
   | 12 | V | 19.5, 13.0, 6.6 min, 89K, 837 | 17.2, 12.7, 4.6 min, 85K, 797 |
   | 12 | VF | 16.4, 14.2, 2.2 min, 97K, 947 | 14.5, 11.7, 2.8 min, 78K, 768 |
   | 20 | V | 26.0, 16.1, 9.9 min, 108K, 973 | 20.4, 15.9, 4.5 min, 105K, 919 |
   | 20 | VF | 33.6, 19.5, 14.1 min, 130K, 1225 | 16.8, 14.1, 2.7 min, 85K, 876 |

   All accepted. Valley-freedom came from the block sets in both arms: every route a router can
   ever hold is checked to be valley-free by computation. Arm B again used `SystemCBGraph`, and
   the chains for VF.

   Over all 24 trials, means per arm and size (agent time, model time, tool time, output tokens):

   | k | arm A | arm B |
   | ---: | --- | --- |
   | 4 | 13.6, 12.3, 1.4 min, 80K | 12.1, 11.0, 1.0 min, 74K |
   | 12 | 18.0, 14.3, 3.8 min, 96K | 16.2, 12.3, 3.8 min, 83K |
   | 20 | 26.0, 16.1, 10.0 min, 106K | 18.3, 13.4, 5.0 min, 86K |

   Arm B is ahead at every size, and the gap grows with size: in agent time 11%, 10%, 30%; in
   model time 11%, 14%, 17%; in output tokens 8%, 14%, 18%. Tool time, mostly the agents' own
   evaluations on the model in Lean's interpreter, makes most of the gap at 20 pods.
   `harness/summarize.py` reports model and tool time separately.

   **P2b, 40 pods** (amendment of 2026-12-06): does the strategy move from `native_decide` to
   more manual proofs when the network grows? R and RF, both arms, same budget, images at
   `7c2be17`, run 2026-12-06 05:57 to 09:25 EST. V and VF were not run (the user's decision
   after R and RF). Agent time, model time, tool time, output tokens, lines, grading time:

   | property | arm A | arm B |
   | --- | --- | --- |
   | R | 40.1, 18.4, 21.7 min, 114K, 950, 83 s | 47.7, 17.9, 29.8 min, 115K, 934, 108 s |
   | RF | 30.7, 21.4, 9.3 min, 137K, 1093, 83 s | 52.5, 17.1, 35.4 min, 100K, 835, 668 s |

   All four accepted. Means over R and RF (agent time, model time, tool time, output tokens),
   against the same two properties at 20 pods:

   | pods | arm A | arm B |
   | ---: | --- | --- |
   | 20 | 22.3, 14.4, 7.9 min, 93K | 18.1, 11.7, 6.4 min, 78K |
   | 40 | 35.4, 19.9, 15.5 min, 125K | 50.1, 17.5, 32.6 min, 108K |

   **Strategy.** No agent moved to a manual proof. At 20 pods every solution was already a
   theorem for any network that passes a Boolean check, instantiated by `native_decide`; at
   40 pods all four kept that design (no symmetry argument, no proof by hand about the
   configurations; `decide` appears only on small facts) and engineered the computation
   instead:

   | trial | what changed at 40 pods |
   | --- | --- |
   | A, R | route sets computed incrementally (100 s interpreted, 656,802 routes); the checks split into 8 modules of routers (by index mod 8) plus a global one, one `native_decide` each, built in parallel (about 25 s each); tried on 4, 12 and 20 pods first |
   | A, RF | the checks split into 8 modules of 250 routers plus the origin check, built in parallel (15 to 25 s each); pipeline tried on 4 and 12 pods; a sanity check that asking for 21 disjoint paths (only 20 exist) evaluates to false |
   | B, R | a semi-naive, hash-indexed fixpoint for the route sets; dropped a second block (the link subnets) that doubled the computation; one `native_decide` (51 s); tried on 4, 12 and 20 pods |
   | B, RF | one `native_decide` over route sets, the CB-graph (32,000 edges) and 800 × 20 chains found by the library's `findChains`, which takes 13 minutes to build; tried on 4 and 20 pods |

   Each agent wrote the generic proof first (16 to 26 minutes) and then spent 9 to 31 minutes
   making the 40-pod instance cheap enough to check. That phase is new: it shows
   in tool time (doubled for arm A, five times for arm B) and in the number of modules with a
   `native_decide` (one or two at 20 pods; nine and eleven for arm A at 40).

   **Arms.** Arm B still writes less (14% fewer output tokens, 12% less model time) but is
   slower in agent time at 40 pods: its single `native_decide` runs the library's untrusted
   chain search (one breadth-first search per edge router and chain) in the interpreter, and
   it did not split the check, so its builds and its grading (11 minutes for RF) take longer.
   Arm A split its checks across modules in both trials, which Lake builds in parallel.

   **Deviations.** In A's R trial, a waiting loop the agent left in the background (its
   `pgrep` matched itself) kept Claude Code from exiting after the agent's final answer; I ended
   the loop 13 minutes later and the agent time above is the transcript's (40.1 minutes, not the
   61.5 of wall time; the transcript's two short replies to the background-job notices, 449
   output tokens, are included). `run_trial.py` now stops a container 60 s after the agent's
   final result and records `result_seconds`. Restarting the runner for that change cut off
   B's R trial a second after it started; it was rerun from scratch.

5. **P3, checking** with comparator, **P4, analysis**.

## 8. Risks

- **Model size at 20 pods.** The model takes 6 minutes and several GB to build, and every
  workspace needs it prebuilt. Evaluating one update of a core (20 neighbors, 700 prefixes) by
  `native_decide` is fine; a synchronous run of the whole network is not something a proof can
  afford to repeat per obligation.
- **Floor effects** at 12 and 20 pods for arm A, and possibly for both arms on RF and VF.
- **Theory redesign.** The CB-graph module may change shape (`cb-graphs.md`); arm B's library
  is frozen at the commit the images are built from (`.commit` in each workspace).
- **Grading at 20 pods.** `comparator` replays the exported environment, the 20-pod model
  included, in the kernel: 42 to 44 s for the reference proofs (`selfcheck.sh 20`).

## 9. Open questions

1. Arms: settled, A (specification and `Lemmas/`) versus B (specification and all of
   `LeanBatfishLib`).
2. Failure model: stale links (`FairExcept`, chosen here) versus a network per failure set
   (as in F1).
3. Should `spec/README.md` describe the policies (§3.2), or leave them to the configurations'
   comments as now? Describing them comes close to describing the invariant.

## 10. Layout

```
experiments/fattree/
  plan.md              this plan
  generate.py          configurations of a k-pod fat tree
  spec/                what agents get: README, Spec.lean, Properties/, Challenges/K<k>/,
    k4/ k12/ k20/        configs/, export/ (large answer files git-ignored), Model.lean
  validation/Main.lean sampling with the dynamics (`lake exe fattree-validate`)
  reference/           reference proofs of R and RF (not given to agents)
  harness/             images, prompts, trial runner, grading, self-check
  runs/, results/      written by the harness: the agents' folders, and transcripts and grades
```
