# Fat-tree agent experiment

Does a Lean library help an LLM agent prove eventually stable properties of data-center fat
trees, and how does the help change as the network grows? Each trial gives one agent (Claude
Code, headless, in an isolated container) one theorem about one fat tree and a budget, and
grades what it writes with `comparator`.

## Materials

- `generate.py K` writes the configurations of the fat tree with `K` pods into
  `spec/k<K>/configs/`. Sizes: 4, 12, 20 and 40 pods (20, 180, 500 and 2,000 routers).
- `spec/` is what the agents get: the snapshots and their Lean models (`k<K>/`), the vocabulary
  (`Spec.lean`), the four properties (`Properties/`) and the theorems to prove, left as `sorry`
  (`Challenges/K<K>/`). `spec/README.md` describes the networks and the properties.
- `validation/` samples the properties' settings with the dynamics
  (`lake exe fattree-validate`).
- `reference/` and `reference-c/` are our own proofs of R and RF, never given to agents. They
  show that the challenges can be proved and they test the grading.
- `harness/` runs and grades the trials (`harness/README.md`).
- `history/` holds the plans and results of the runs made so far.

The properties, for the destination `edge0_0`'s server subnet:

| | Name | Requirement |
| --- | --- | --- |
| R | `Reach` | every router selects a BGP route for the destination |
| RF | `ReachDespiteFailures` | every edge router does, when any `k/2 - 1` links fail |
| V | `ValleyFree` | R, and every selected route is valley-free |
| VF | `ValleyFreeDespiteFailures` | RF, and every route any router selects is valley-free |

## Groups

The three groups get the same task, model and budget, and differ in the library and in what
their instructions say about it (`harness/prompt.py`):

| | Group A | Group B | Group C |
| --- | --- | --- | --- |
| `LeanBatfish/`, `spec/` | yes | yes | yes |
| `LeanBatfishLib/Lemmas/` (facts about the definitions) | yes | yes | yes |
| `LeanBatfishLib/CBGraph/` (converges-before graphs) | no | yes | yes |
| `LeanBatfishLib/Smt/` and lean-crush (SMT solver, Z3 and cvc5) | no | no | yes |
| Method | free | free | symbolic interfaces, link conditions by the solver |

- **Group A** has the specification and the lemmas. It learns nothing of CB-graphs: its
  workspace also leaves out the protocol view of routing systems
  (`Theory/Protocol`, `Theory/SystemProtocol`), which exists for them.
- **Group B** also has the CB-graph theory. Its agents have always proved the properties by
  computing each router's set of routes and checking it with `native_decide`.
- **Group C** also has the SMT library, and its rules require the symbolic method
  (`harness/files/RULES-c.md`): interfaces and converged predicates are predicates on routes'
  attributes, every condition about the routes a link carries is proved by the solver, and
  `native_decide` only checks facts that mention no route. Grading rejects the finite-list
  invariant and a proof that does not depend on the solver's axiom, and accepted solutions are
  read by hand against the rules.

No group gets `LeanBatfishLib/Methods/`, the references, the plans or the harness.

The reference proofs follow the two methods. `reference/` computes the route sets (group B's
way). `reference-c/` states the interfaces by role, with regular expressions on AS paths, and
proves the conditions of all the links with the solver (group C's way): `link_classes` groups
the links into classes that differ only in the routers' AS numbers and addresses, proves one
condition per class, and checks by computation that every link is of a class
(`reference-c/gen/generate.py` writes the two modules of each size). `reference-c/K4/Selection`
is an example of proving which route a router selects.

| Pods | Link conditions | Classes | Symbolic proof builds in | Computed proof builds in |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 66 | 16 | 5.7 s | 1.8 s |
| 12 | 1,734 | 24 | 10 s | 3.1 s |
| 20 | 8,010 | 32 | 20 s | 11 s |

(Clean builds of the per-size modules on a 10-core Apple M-series machine that another job was
loading; R and RF together.)

## Running it

On a machine with Docker, Python 3.10 or later and git (Linux or macOS, x86-64 or arm64; 10
cores and 32 GB of memory are enough):

```sh
git submodule update --init external/lean-crush
cd experiments/fattree
harness/build-images.sh                 # the three images and the proxy, about 2 hours
harness/selfcheck.sh 4 12               # grading and isolation; prints how long grading takes
export CLAUDE_CODE_OAUTH_TOKEN=...      # or ANTHROPIC_API_KEY
harness/run_all.py --dry-run --properties R,RF --sizes 4,12     # the trials, in order
harness/launch.sh --properties R,RF --sizes 4,12                # run them, detached
harness/summarize.py                    # the results so far, as a table
```

Trials run one at a time, each with 3 hours, 40 million tokens, 6 CPUs and 20 GB
(`--hours`, `--tokens`, `FT_CPUS`, `FT_MEMORY`). A trial writes its transcript, grading log
and `meta.json` to `results/<id>/` and the agent's solution to `runs/<id>/`; both folders are
git-ignored. The images are built from the committed repository (`git archive HEAD`), so
commit before building.

To build the models and the references outside Docker, unpack the 40-pod model's inputs first
(`tar -xJf spec/k40/export/inputs.tar.xz -C spec/k40/export`), then `lake build experiments`,
`lake build FatTreeReferenceCProofs` (needs Z3 on `PATH`).

## Runs so far

All on one machine (Apple M-series, 10 cores), one trial per cell, Opus. Details in
`history/`, which uses the earlier names: arms A and B are groups A and B, and arm C″ is
group C.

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
