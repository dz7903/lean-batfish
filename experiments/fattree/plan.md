# Plan of the full run (December 2026)

The full design of the experiment, run again from scratch on a new machine, with two changes
to the design: groups B and C must use the converges-before graphs (CB-graphs), and the policy
`plain` also gets the 40-pod fat tree. The earlier runs (`history/`) are not reused: this
machine is a different environment, so every trial runs again here.

## 1. What changes

| | Before (`README.md`, `history/`) | Now |
| --- | --- | --- |
| Group A | specification and lemmas, method free | the same |
| Group B | also the CB-graph theory, method free (its agents used it anyway) | also the CB-graph theory, **which the proof must use** |
| Group C | also the SMT library; symbolic interfaces, link conditions by the solver | also the SMT library; **the CB-graph and the solver both required** |
| 40 pods | `guarded` only | `guarded` and `plain` |
| Trials | 156 | 168 |
| Machine | Apple M-series, 10 cores, Docker Desktop | the server below |

Groups B and C differ from A in the library they get and in a method they must follow; group A
remains the baseline with no required method.

## 2. Environment

- **Server**: Dell PowerEdge R640, x86-64, 16 cores, 251 GB of memory, 760 GB of free disk,
  Ubuntu 20.04, Docker 29.10 (snap). It is shared: trials run one at a time, each container
  limited to 6 CPUs and 20 GB as before (`FT_CPUS`, `FT_MEMORY`), so that the conditions match
  the design and do not depend on the other users' load more than necessary.
- **Kernel**: 5.15 (Ubuntu's HWE kernel for 20.04) or later. `comparator` builds the challenge
  and the solution inside `landrun`, which needs Landlock (Linux 5.13 or later). The server ran
  5.4, and `landrun` there fails with "kernel supports Landlock ABI v0 ... needs ABI v1".
  Grading keeps comparator's sandbox as designed. It is not weakened with `--best-effort`.
- **Python**: the harness needs Python 3.10 or later and the server has 3.8. Use a Python 3.12
  virtual environment (`source ~/.venvs/fattree/bin/activate`, made with `uv`).
- **Credentials**: `CLAUDE_CODE_OAUTH_TOKEN`, exported by a script outside the repository
  (`source ../../../claude-token.sh` from `experiments/fattree/`). It is never written to the
  repository, the images or the logs.
- **Model**: `opus` (`claude-opus-5-5`). Budget per trial: 3 hours, 40 million tokens.

## 3. Design

Group (A, B, C) × policy (`plain`, `guarded`, `open`, `irregular`) × property (R, RF, V, VF)
× size (4, 12, 20 pods under every policy; 40 pods under `guarded` and `plain`): 3 × (4 × 4 ×
3 + 2 × 4) = **168 trials**, one per cell. The order and the skip rule stay those of
`harness/run_all.py`: smallest size first, then policy by policy, the order of the groups in
each cell drawn once with the fixed seed. A cell at a larger size is skipped when every group
failed it at the next smaller size of the same policy. The full set is run (no `--groups`,
`--policies`, `--properties` or `--sizes` filter) and no `--prefix`.

## 4. The methods of groups B and C

### Group B: the proof uses a CB-graph

Rules (`harness/files/RULES-b.md`, appended to `RULES.md` for groups B and C):

- The eventual stability of the property is concluded from the library's CB-graph theorems:
  a `SystemCBGraph` or an `IndexedCBGraph` of the network, with the conclusion taken from
  `eventuallyStable`, `eventuallyStableExcept`, `eventuallyStable_chains` or
  `eventuallyStable_tolerates`. With failed links (RF, VF), the failures are handled by the
  CB-graph (link-disjoint chains or the `Except` forms), not by a separate argument.
- The proof does not replace the CB-graph with its own induction over time or over the
  routers that leads to eventual stability, and does not reprove the CB-graph theory.
- How the CB-graph's invariant and converged predicates are established is free: computed
  route sets with `native_decide` are allowed, as group B's agents did before.

Checks:

- `harness/files/uses-cbgraph.sh <trial> <policy> <k> <Name>`, run after comparator: a Lean
  script that walks the constants the solution's theorem depends on (through the declarations
  of the solution's own modules) and requires one of the theorems above among them. It works
  like `uses-solver.sh`, which looks for `Crush.crushSorry` among the axioms.
- A hand review of every accepted solution against `RULES-b.md`: that the CB-graph is the
  argument and not mentioned only to pass the check.

Prompt (`harness/prompt.py`): group B's paragraph on `LeanBatfishLib/CBGraph/` states the
requirement, and the checks, the way group C's paragraph states its own now.

### Group C: the CB-graph and the solver

Group C follows group B's rules and also its present rules (`RULES-c.md`): symbolic
interfaces through `KeepsBlockP`, symbolic converged predicates, every condition about the
routes a link carries proved by the solver, and computation only on facts that mention no
route. Grading runs the audit (which also rejects the finite-list invariant), comparator,
`uses-cbgraph.sh` and `uses-solver.sh`, and the hand review checks both methods. The prompt
states both requirements. The symbolic reference proofs (`reference-c/`) already work this way.

### Hand review

Every accepted solution of groups B and C is read against its rules, and the verdict
(compliant or not, with the reason) is recorded in `results/<id>/review.md` and in the
summary table. A non-compliant solution counts as not accepted. Group A's solutions are not
reviewed beyond grading.

## 5. The 40-pod fat tree under `plain`

1. `python3 generate.py 40 --policy plain` writes the configurations to `spec/plain/k40/configs/`.
2. Batfish's export: build and start the Batfish service from `external/batfish` (branch
   `lean-batfish`; Java and Maven are on the server), then
   `tools/export.py experiments/fattree/spec/plain/k40`. `plain` drops nothing, so the BGP
   tables are larger than under `guarded`, and the export may need more memory and time than
   the `guarded` one did.
3. As for `guarded`: track the model's inputs compressed (`spec/plain/k40/export/inputs.tar.xz`
   with `SHA256SUMS`), and ignore the large answers in `.gitignore`.
4. `challenges.py` writes the model and the four challenges (`spec/plain/Challenges/K40/`).
5. Lake: the 40-pod targets cover both policies (`FatTree40` in `lakefile.toml` and in the
   workspace's lakefile in `harness/workspace.sh`, which also unpacks and checks the inputs of
   both). Every image then builds two 40-pod models (about 20 minutes and 14 GB each, under
   `guarded`).
6. `prompt.py` (`POLICIES`), `run_all.py`, `spec/README.md` and `README.md` list the new size.
7. The symbolic reference proof (`reference-c/gen/generate.py`) at 40 pods for `plain`, and
   for `guarded`, which has only the computed reference at 40 pods now. Then `selfcheck.sh 40`
   grades both. If the reference does not build within the limits of a trial's container (6
   CPUs, 20 GB), that is recorded, and the 40-pod cells still run.
8. Optional: the sampler (`validation/`) on the new model, as at the other sizes.

## 6. Steps before the first trial

1. Kernel 5.15 on the server and a reboot. Check that `/sys/kernel/security/lsm` lists
   `landlock` and that `landrun` runs a command in a container without `--best-effort`.
2. The changes of §4 and §5, committed and pushed (the images are built from `git archive
   HEAD`).
3. `harness/build-images.sh`: the proxy and the three groups' images.
4. `harness/selfcheck.sh 4 12 20 40`, extended for the changes:
   - group B's and C's images reject a correct proof without a CB-graph (a decoy) in
     `uses-cbgraph.sh`, and accept the reference proofs, which all use CB-graphs;
   - grading accepts the references under `plain` and `guarded` at 40 pods;
   - the rest as now: unfilled challenges rejected, the solver's axiom required in group C,
     egress closed except for the Anthropic API.
   Every check must pass. The log (`harness/build/selfcheck.log`) gives the grading times.
5. `harness/run_all.py --dry-run` lists the 168 trials in order.
6. `harness/launch.sh`, then `harness/summarize.py` as the trials finish.

## 7. Data and outcomes

As before for every trial: transcript, grading log and `meta.json` in `results/<id>/`, the
solution in `runs/<id>/`. Outcome: accepted (graded and, for B and C, compliant on review), or
how it failed (time, tokens, a rejected solution, a non-compliant one). Effort: agent, model
and tool time, cost, tokens (all and output), tool calls, `lake build` calls, lines of the
solution, grading time. `summarize.py` adds the review's verdict.

Expected cost, from the earlier runs (not a measurement): groups A and B took 11 to 50
minutes and $4 to $6 per trial, group C 23 to 95 minutes and $9 to $21 on the older library.
The three new policies and the required methods may take longer. At 3 hours per trial at most,
the full set takes several days of machine time, and up to three weeks if every trial used its
whole budget.

## 8. Risks and open points

- **The kernel upgrade**: the server is bare metal and reached remotely. The new kernel boots
  once through `grub-reboot`, with the running 5.4 kernel kept as the default, so that a power
  cycle through the iDRAC brings back the old kernel if the new one does not come up.
- **The jammy repository**: the server's APT sources include `jammy-security` next to focal.
  The kernel is installed by exact focal versions, so that no jammy package (such as libc6
  2.35) is installed.
- **Usage limits** of the subscription token on a run of several days: `run_all.py` skips the
  trials that have `meta.json`, so the run can restart after an interruption. A trial cut
  short by a usage limit (not by its own budget) is run again and marked as such.
- **Group B's enforcement changes the comparison** with the earlier runs, where group B's
  method was free. Since those agents always used `SystemCBGraph`, the rule mostly writes down
  what they did. The earlier numbers are not mixed with the new ones in any case.
- **The size of the 40-pod `plain` model** (§5, step 2) is unknown until it is exported.
