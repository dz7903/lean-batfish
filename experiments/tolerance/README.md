# Fault-tolerance agent experiment

How many failed links does a fat tree survive, when its routing policy closes each link to
some of the traffic? Each trial gives one agent (Claude Code, headless, in an isolated
container) one fat tree, and asks for a number and two proofs: the network's fault tolerance,
that the network tolerates that many failed links, and that it does not tolerate one more.
The answer is graded with `comparator`.

This follows the fat-tree agent experiment (`experiments/fattree/`), with the same three
groups, and changes what is asked. There the fat trees are regular, every challenge states the
number of failures (`k/2 - 1`), and a proof only shows that the network survives them. Here the
policy is drawn at random, so the networks have no symmetry to lean on, the agent has to find
the number, and half of the task is a negative result: a set of links whose failure does cut
a router off.

## The networks

`generate.py` writes them. The topology is the fat tree with `k` pods; the routing is eBGP,
one AS per router. What is new is the policy:

1. **A random assignment.** Every edge router hosts one of four tenants, drawn uniformly, and
   every link is closed to each tenant independently with probability 10% (the assignment
   `light`) or 20% (`heavy`). So for every pair of edge routers the assignment says which links
   a route from one to the other may take: those open to the tenant of the router that
   announces it.
2. **Communities enforce it**, and nothing else does: no route map matches a prefix or an AS
   path. An edge router tags what it announces with its tenant's community (`65100:<t>`). Each
   router has one route map per neighbor, which refuses the routes of the tenants the link is
   closed to. Routes that have gone down a link carry `65000:1` and are never sent or accepted
   up again, which keeps paths valley-free.
3. **The assignment fixes the fault tolerance.** For the destination, `edge0_0`'s server
   subnet, the links open to its tenant form a graph, and an edge router keeps a route as long
   as one path of that graph survives. By Menger's theorem the largest number of failed links
   that no edge router notices is one less than the smallest number of link-disjoint paths to
   an edge router. `generate.py --answers` computes it (`answers.json`), with an edge router
   that is cut off and a smallest set of links that cuts it.

The seed of each network is the first for which the fault tolerance is at least 2 (at least 1
at 4 pods, where a fat tree tolerates no more).

| Assignment | Pods | Routers | Links | Links closed to the destination's tenant | Fault tolerance | In a fat tree without closed links |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `light` | 4 | 20 | 32 | 1 | 1 | 1 |
| | 12 | 180 | 864 | 83 | 3 | 5 |
| | 20 | 500 | 4,000 | 409 | 5 | 9 |
| `heavy` | 4 | 20 | 32 | 2 | 1 | 1 |
| | 12 | 180 | 864 | 185 | 2 | 5 |
| | 20 | 500 | 4,000 | 829 | 2 | 9 |

`validation/routes.py` checks the graph against Batfish's own simulation: the routers that
have a route to the destination are those the graph reaches.

## The challenge

`spec/` is what the agents get: the snapshots and their Lean models (`<assignment>/k<K>/`),
the vocabulary (`Spec.lean`), the requirement (`Properties/Reach.lean`: every edge router
selects a BGP route for the destination) and the challenge of each network
(`<assignment>/Challenges/K<K>/FaultTolerance.lean`). `spec/README.md` describes them. A
challenge leaves three things open, in `Tolerance.<Assignment>.K<k>`:

```lean
def tolerance : Nat := sorry

theorem tolerates : Tolerates network (Reach.Requirement network) tolerance := by
  sorry

theorem not_more : ¬ Tolerates network (Reach.Requirement network) (tolerance + 1) := by
  sorry
```

`Tolerates N P f` says that `P` is eventually stable whichever links fail, as long as they are
at most `f`. The two theorems have one solution, so grading does not need to know it; it only
requires that `tolerance` is a number that Lean computes (`#eval` prints it), since a
definition by `Classical.choice` would satisfy both theorems without saying anything.
`challenges.py` writes the models and the challenges.

## Groups

The three groups get the same task, model and budget, and differ in the library and in what
their instructions say about it (`harness/prompt.py`), as in the fat-tree experiment:

| | Group A | Group B | Group C |
| --- | --- | --- | --- |
| `LeanBatfish/`, `spec/` | yes | yes | yes |
| `LeanBatfishLib/Lemmas/` (facts about the definitions) | yes | yes | yes |
| `LeanBatfishLib/CBGraph/` (converges-before graphs) | no | yes | yes |
| `LeanBatfishLib/Smt/` and lean-crush (SMT solver, Z3 and cvc5) | no | no | yes |
| Method | free | free | symbolic interfaces, link conditions by the solver |

Two things in the library meet this task differently than the earlier one:

* The CB-graph library proves that a property survives failures from link-disjoint chains
  (`chainsOk`), and finds chains greedily (`findChains`). On these graphs the greedy search
  misses chains: a maximum set needs a search that gives links back (a maximum flow).
* No group has a lemma for the upper bound. That a property is *not* eventually stable under
  some failures takes a schedule and an argument about the run under it.

## The reference proof

`reference/` proves all six challenges the same way, in group C's style; it is never given to
agents. It shows that the challenges can be proved and it tests the grading.

* `Proof.lean` has both bounds for any network that meets its conditions. The lower bound is
  the CB-graph of the fat-tree experiment's symbolic proof: interfaces `P` (the routes a router
  ever holds for the destination) and good routes `G` (those it ends up selecting), CB-edges
  along which good routes spread, and `k + 1` link-disjoint chains to every edge router. The
  upper bound is by a cut: links `F` and a set `S` of routers such that every link into `S`
  has failed or lets no route of its sender's interface through. Under the schedule in which
  the links of `F` are down from the start (`downSchedule`, fair except on `F`), no router of
  `S` ever holds a route for the destination: the step lemma of the invariant (`step_blockP`),
  applied with the empty interface for the routers of `S` and for what is read over a failed
  link.
* `Table.lean` reduces the conditions on routes to one verification condition per link and
  kind: whatever is sent fits the receiver's interface; on a CB-edge (an open link in the
  direction of the route) a good route gets through; on a closed link, and on a link that
  goes up from a router whose routes have all come down, nothing gets through. `link_classes`
  proves them by classes with the SMT solver. The interfaces are by role: the tenant's
  community and no other tenant's, `DOWN` or not, the origin's AS in the path, and a regular
  expression for the paths of the routers that pass routes on. An aggregation router of the
  destination's pod may also hold what a core sends back, so its good routes are those from
  below, which win selection by local preference (a condition for the solver too).
* `Flow.lean` computes the chains and the cut from the CB-edges by a maximum flow. It is not
  trusted: `chainsOk` checks the chains and `cutCheck` the cut, in one `native_decide` with the
  other checks that mention no route.
* `gen/generate.py` writes what differs between networks (`<assignment>/K<k>/`): the roles of
  the routers, the links closed to the destination's tenant, the fault tolerance and the
  router to cut off.

| Assignment | Pods | Fault tolerance proved | Link conditions | Classes | The proof builds in |
| --- | ---: | ---: | ---: | ---: | ---: |
| `light` | 4 | 1 | 124 | 42 | 13 s |
| | 12 | 3 | 3,425 | 216 | 47 s |
| | 20 | 5 | 15,913 | 280 | 66 s |
| `heavy` | 4 | 1 | 124 | 85 | 15 s |
| | 12 | 2 | 3,425 | 288 | 50 s |
| | 20 | 2 | 15,921 | 346 | 56 s |

(Builds of the generated proof module of each network, one network at a time, on a 10-core
Apple M-series machine that other jobs were loading. The numbers agree with `answers.json`.
All of `lake build tolerance ToleranceReferenceProofs`, the six models, challenges and proofs,
takes two and a half minutes.)

## Running it

On a machine with Docker, Python 3.10 or later and git (Linux or macOS, x86-64 or arm64; 10
cores and 32 GB of memory are enough):

```sh
git submodule update --init external/lean-crush
cd experiments/tolerance
harness/build-images.sh                 # the three images and the proxy
harness/selfcheck.sh 4 12               # grading and isolation; prints how long grading takes
export CLAUDE_CODE_OAUTH_TOKEN=...      # or ANTHROPIC_API_KEY
harness/run_all.py --dry-run            # the 18 trials, in order
harness/launch.sh --sizes 4,12          # run them, detached
harness/summarize.py                    # the results so far, as a table
```

Trials run one at a time, each with 3 hours, 40 million tokens, 6 CPUs and 20 GB (`--hours`,
`--tokens`, `FT_CPUS`, `FT_MEMORY`). A trial writes its transcript, grading log and `meta.json`
to `results/<id>/` and the agent's solution to `runs/<id>/`; both folders are git-ignored. The
images are built from the committed repository (`git archive HEAD`), so commit before
building. An image holds the six models, so it is built once per group. `harness/README.md`
has the details.

To build the models and the reference proofs outside Docker, unpack the 20-pod models' inputs
first (`tar -xJf spec/<assignment>/k20/export/inputs.tar.xz -C spec/<assignment>/k20/export`,
for both assignments), then `lake build tolerance` and `lake build ToleranceReferenceProofs`
(needs Z3 on `PATH`).

To change the networks: edit `generate.py` (the assignments, the sizes, the seed rule), then

```sh
python3 experiments/tolerance/generate.py --all       # the configurations
tools/batfish/run.sh                                   # the Batfish service (see AGENTS.md)
experiments/tolerance/export.sh                        # Batfish's models, the 20-pod inputs packed
python3 experiments/tolerance/generate.py --answers    # answers.json
python3 experiments/tolerance/challenges.py            # the Lean models and the challenges
python3 experiments/tolerance/reference/gen/generate.py --all
```

## Runs so far

None. The networks, the challenges, the reference proofs and the harness are written, and the
reference proofs build on the machine they were written on. The images of this experiment have
not been built and its self-check has not run: both are for the server the trials will run on.
The grading scripts were tried once by hand, in the fat-tree experiment's group C image with
this experiment's files copied in: `check.sh` rejects the unfilled challenge, `value.sh`
rejects a `tolerance` defined by `Classical.choice`, and the reference solutions at 4 pods
(`light`) and 12 pods (`heavy`) are accepted.
