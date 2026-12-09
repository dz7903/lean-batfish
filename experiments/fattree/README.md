# Fat-tree agent experiment

Does a Lean library help an LLM agent prove eventually stable properties of data-center fat
trees, and how does the help change with the size of the network and with its routing policy?
Each trial gives one agent (Claude Code, headless, in an isolated container) one theorem about
one fat tree and a budget, and grades what it writes with `comparator`.

## Materials

- `generate.py K --policy P` writes the configurations of the fat tree with `K` pods under the
  policy `P` into `spec/<P>/k<K>/configs/`. Sizes: 4, 12 and 20 pods (20, 180 and 500 routers)
  under every policy, and 40 pods (2,000 routers) under `guarded` and `plain`.
- `challenges.py` writes the Lean model and the four challenges of every exported snapshot.
- `spec/` is what the agents get: the snapshots and their Lean models (`<policy>/k<K>/`), the
  vocabulary (`Spec.lean`), the requirements (`Properties/`) and the theorems to prove, left as
  `sorry` (`<policy>/Challenges/K<K>/`). `spec/README.md` describes the networks, the policies
  and the properties.
- `validation/` samples the properties' settings with the dynamics
  (`lake exe fattree-validate <export> <samples> [sets] [policy]`).
- `reference/` and `reference-c/` are our own proofs of R and RF, never given to agents. They
  show that the challenges can be proved and they test the grading.
- `harness/` runs and grades the trials (`harness/README.md`).
- `history/` holds the plans and results of the runs made so far.
- `plan.md` is the plan of the full run now under way: groups B and C required to use
  CB-graphs, 40 pods also under `plain`, every trial run again on a new machine. Where it
  differs from this README, it is the plan.

## Policies

| Policy | In short | What it asks of a proof |
| --- | --- | --- |
| `plain` | no routing policy; BGP's shortest AS path and loop check decide | which route a router selects: nothing is dropped, so a router also holds longer paths, for a while or when links fail |
| `guarded` | routes are tagged when they go down and never sent up again; filters on prefixes and AS paths; one drained router | policies with communities, prefix lists and AS-path regular expressions |
| `open` | `guarded`, and every core has a WAN neighbor outside the snapshot that may announce anything | an environment: whatever comes from outside, at every update, must leave the routes to the destination alone |
| `irregular` | `guarded` with legacy AS numbers in some pods, several drained routers, preferred neighbors, MEDs, extra communities and a few absent links | the same as `guarded` without the symmetry: many more kinds of links |

Every policy has the challenges R, RF, V and VF for the destination `edge0_0`'s server subnet,
with the same file and theorem names (`reach`, `reach_despite_failures`, `valley_free`,
`valley_free_despite_failures` in `FatTree.<Policy>.K<k>`):

| | `guarded`, `irregular` | `plain` | `open` |
| --- | --- | --- | --- |
| R | every router selects a BGP route for the destination | the same | the same, whatever comes from outside, and the selected routes are those `edge0_0` originated |
| RF | every edge router does, when any `k/2 - 1` links fail | the same | the same, with the two additions of R |
| V | R, and every selected route is valley-free | R, and every route an edge router selects is valley-free | as `guarded`, whatever comes from outside |
| VF | RF, and every route any router selects is valley-free | RF, and every route an edge router selects is valley-free | as `guarded`, whatever comes from outside |

Under `plain` a failed link can leave an aggregation router or a core with valley paths only,
so its V and VF are about the edge routers, which always keep a shortest path. The sampler
shows both: no violation of the properties as stated, and valley paths at other routers for 9
of the 40 failure sets it tries at 4 pods.

## Groups

The three groups get the same task, model and budget, and differ in the library and in what
their instructions say about it (`harness/prompt.py`):

| | Group A | Group B | Group C |
| --- | --- | --- | --- |
| `LeanBatfish/`, `spec/` | yes | yes | yes |
| `LeanBatfishLib/Lemmas/` (facts about the definitions) | yes | yes | yes |
| `LeanBatfishLib/CBGraph/` (converges-before graphs) | no | yes | yes |
| `LeanBatfishLib/Smt/` and lean-crush (SMT solver, Z3 and cvc5) | no | no | yes |
| Method | free | a CB-graph | a CB-graph; symbolic interfaces, link conditions by the solver |

- **Group A** has the specification and the lemmas. It learns nothing of CB-graphs: its
  workspace also leaves out the protocol view of routing systems
  (`Theory/Protocol`, `Theory/SystemProtocol`), which exists for them.
- **Group B** also has the CB-graph theory, and its rules require it
  (`harness/files/RULES-b.md`): the property's eventual stability is concluded from the
  library's CB-graph theorems (`SystemCBGraph` or `IndexedCBGraph`, `eventuallyStable*`), not
  from an induction of the proof's own. How the CB-graph's invariant is established is free; in
  the earlier runs its agents computed each router's set of routes and checked it with
  `native_decide`. Grading rejects a proof whose theorem does not depend on one of those
  theorems (`uses-cbgraph.sh`), and accepted solutions are read by hand against the rules.
- **Group C** also has the SMT library, and its rules require group B's CB-graph and the
  symbolic method (`harness/files/RULES-c.md`): interfaces and converged predicates are predicates on routes'
  attributes, every condition about the routes a link carries is proved by the solver, and
  `native_decide` only checks facts that mention no route. Grading rejects the finite-list
  invariant and a proof that does not depend on the solver's axiom, and accepted solutions are
  read by hand against the rules.

No group gets `LeanBatfishLib/Methods/`, the references, the plans or the harness. A workspace
holds the snapshots of every policy.

## Reference proofs

`reference-c/` proves R and RF for every policy at 4, 12 and 20 pods, by group C's method, with
one proof for all of them (`reference-c/Proof.lean`, `Table.lean`). A network gives it, for
each of six roles of routers (the origin `edge0_0`, the aggregation and the other edge routers
of its pod, the cores, the aggregation and the edge routers of the other pods):

* the **interface**: every route a router of the role ever holds for the destination;
* the **good routes**: those it ends up selecting;

and the CB-graph spreads "the router selects a good route that it advertises" from the origin
along the links between certain roles, the same under every policy. What is proved for a
network is then the same list everywhere:

* on every link, whatever the sender's interface sends fits the receiver's interface; on a
  CB-edge, a good route of the sender arrives as a good route of the receiver. `link_classes`
  groups the links into classes that differ only in the routers' AS numbers and addresses,
  proves one condition per class with the SMT solver, and checks by computation that every
  link is of a class;
* at every role, a good route beats every other route of the interface in BGP's selection
  (also for the solver);
* facts that mention no route, by one `native_decide`: the checks on the network, that every
  session with a neighbor outside rejects the destination, and the chains of the CB-graph (one
  to every router, `k/2` link-disjoint ones to every edge router).

Only the interfaces differ, and `reference-c/gen/generate.py` writes them:

| Policy | Interface of a role | Good routes |
| --- | --- | --- |
| `guarded`, `open`, `irregular` | an AS path that a regular expression describes, with the community `65000:1` or without | all of them: the policy drops what must not be used |
| `plain` | a path from `edge0_0` that has the role's distance in ASes and that a regular expression describes, or a longer one | the shortest |

Under `open` the same interfaces also give that every selected route is `edge0_0`'s: an
inclusion of regular expressions, decided in Lean. Under `irregular` the regular expressions
list the legacy AS numbers and the repetitions of the drained routers.

| Policy | Pods | Link conditions | Classes | The proof builds in |
| --- | ---: | ---: | ---: | ---: |
| `plain` | 4 | 98 | 16 | 5 s |
| | 12 | 2,598 | 16 | 7 s |
| | 20 | 12,010 | 16 | 11 s |
| `guarded` | 4 | 98 | 25 | 8 s |
| | 12 | 2,598 | 41 | 14 s |
| | 20 | 12,010 | 57 | 24 s |
| `open` | 4 | 98 | 25 | 12 s |
| | 12 | 2,598 | 41 | 18 s |
| | 20 | 12,010 | 57 | 28 s |
| `irregular` | 4 | 95 | 46 | 11 s |
| | 12 | 2,547 | 148 | 41 s |
| | 20 | 11,767 | 228 | 73 s |

(Clean builds of the two generated modules of a network, R and RF together, on a 10-core Apple
M-series machine that other jobs were loading.)

`reference/` has the earlier computed proofs of R and RF under `guarded`, at 4 to 40 pods:
they compute each router's set of routes (group B's way). There is no reference proof of V and
VF.

## Running it

On a machine with Docker, Python 3.10 or later and git (Linux or macOS, x86-64 or arm64; 10
cores and 32 GB of memory are enough):

```sh
git submodule update --init external/lean-crush
cd experiments/fattree
harness/build-images.sh                 # the three images and the proxy, one to two hours
harness/selfcheck.sh 4 12               # grading and isolation; prints how long grading takes
export CLAUDE_CODE_OAUTH_TOKEN=...      # or ANTHROPIC_API_KEY
harness/run_all.py --dry-run --policies plain,open --properties R,RF --sizes 4,12   # the trials, in order
harness/launch.sh --policies plain,open --properties R,RF --sizes 4,12              # run them, detached
harness/summarize.py                    # the results so far, as a table
```

Trials run one at a time, each with 3 hours, 40 million tokens, 6 CPUs and 20 GB
(`--hours`, `--tokens`, `FT_CPUS`, `FT_MEMORY`). A trial writes its transcript, grading log
and `meta.json` to `results/<id>/` and the agent's solution to `runs/<id>/`; both folders are
git-ignored. The images are built from the committed repository (`git archive HEAD`), so
commit before building. An image holds the models of every policy, so it is built once per
group.

To build the models and the references outside Docker, unpack the 40-pod models' inputs first
(`tar -xJf spec/<policy>/k40/export/inputs.tar.xz -C spec/<policy>/k40/export` for `guarded` and
`plain`), then
`lake build experiments` and `lake build FatTreeReferenceCProofs` (needs Z3 on `PATH`).

To add or change a policy: edit `generate.py`, write the configurations, export them with
Batfish (`tools/export.py experiments/fattree/spec/<policy>/k<K>`, see the repository's
`AGENTS.md` for the Batfish service), run `challenges.py`, and add the modules to
`lakefile.toml` and to `harness/workspace.sh`.

## Runs so far

All on one machine (Apple M-series, 10 cores), one trial per cell, Opus, under the policy
`guarded` only. Details in `history/`, which uses the earlier names: arms A and B are groups A
and B, and arm C″ is group C.

- Groups A and B: all four properties at 4, 12 and 20 pods, and R and RF at 40 pods; 28 trials,
  all accepted. Group B was faster and cheaper.
- An earlier group that had the SMT library with a prompt that only suggested it (arm C)
  never used the solver: all six of its agents computed route sets as group B does. It is
  dropped.
- Group C's rules (arm C′): R and RF at 4 and 12 pods, all four accepted, at 2 to 5 times
  group B's time; most of the extra time at 12 pods went to building per-link verification
  conditions, one solver call per link. One trial on a faster library (arm C″, 4 pods R) was
  accepted. Since then the library proves the links by classes (`link_classes`); no trial has
  run on that yet.
- No trial has run under `plain`, `open` or `irregular`.
