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
- **Kernel**: 6.8 (`6.8.0-149-generic`, Ubuntu's 22.04 HWE kernel, installed alone on the
  20.04 system: three packages, no other change). `comparator` builds the challenge and the
  solution inside `landrun` with `--best-effort` and writable folders. Writable folders need
  Landlock ABI v2 (Linux 5.19), and without it `landrun` disables the sandbox entirely rather
  than apply a weaker one. Kernel 5.4 (no Landlock) and 5.15 (ABI v1) therefore both grade with
  no sandbox. On 6.8 (ABI v4), tested in a container with comparator's own flags: writes and
  moves inside the build folder work, writes to `/etc` and moves out to `/root` are denied.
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

Every accepted solution of groups B and C is read against its rules, and the verdict is
recorded in `results/<id>/review.md`: a first line `verdict: compliant` or `verdict:
non-compliant`, then the reasons. `summarize.py` shows it, and an accepted solution of B or C
counts as accepted only once it is found compliant ("graded, review pending" until then). A
non-compliant solution counts as not accepted. Group A's solutions are not reviewed beyond
grading. The skip rule of `run_all.py` reads grading only, so that the run does not wait for
the reviews.

## 5. The 40-pod fat tree under `plain`

1. `python3 generate.py 40 --policy plain` writes the configurations to `spec/plain/k40/configs/`.
2. Batfish's export: build the Batfish service from `external/batfish` (branch `lean-batfish`,
   `tools/batfish/build.sh`, with Bazel through bazelisk), start it (`tools/batfish/run.sh`),
   then `tools/export.py --model-only experiments/fattree/spec/plain/k40`: only the answers
   the model reads and the sessions, as for `guarded` at 40 pods (Batfish's routes, BGP RIBs
   and FIBs would take gigabytes).
3. As for `guarded`: track the model's inputs compressed (`spec/plain/k40/export/inputs.tar.xz`
   with `SHA256SUMS`), and ignore the large answers in `.gitignore`.
4. `challenges.py` writes the model and the four challenges (`spec/plain/Challenges/K40/`).
5. Lake: the 40-pod targets cover both policies (`FatTree40` in `lakefile.toml` and in the
   workspace's lakefile in `harness/workspace.sh`, which also unpacks and checks the inputs of
   both). Every image then builds two 40-pod models (about 20 minutes and 14 GB each, under
   `guarded`).
6. `prompt.py` (`POLICIES`), `run_all.py`, `spec/README.md` and `README.md` list the new size.
7. The symbolic reference proof (`reference-c/gen/generate.py`) at 40 pods for `plain`, and
   for `guarded`, which has only the computed reference at 40 pods now. The generator reads
   the routers' order and sessions from the 40-pod model (`gen/topology.py`), evaluated in a
   built image. Then `selfcheck.sh 40` grades both. If the reference does not build within the limits of a trial's container (6
   CPUs, 20 GB), that is recorded, and the 40-pod cells still run.
8. Optional: the sampler (`validation/`) on the new model, as at the other sizes.

## 6. Steps before the first trial

1. Kernel 6.8 on the server and a reboot. Check that `/sys/kernel/security/lsm` lists
   `landlock` and that `landrun` enforces comparator's flags in a container. Done 2026-12-09.
2. The changes of §4 and §5, committed and pushed (the images are built from `git archive
   HEAD`).
3. `harness/build-images.sh`: the proxy and the three groups' images.
4. `harness/selfcheck.sh 4 12 20 40`, extended for the changes (passed 2026-12-09, 79 checks,
   images at `acfc112`; grading times below):
   - group B's and C's images reject a correct proof without a CB-graph (a decoy) in
     `uses-cbgraph.sh`, and accept the reference proofs, which all use CB-graphs;
   - grading accepts the references under `plain` and `guarded` at 40 pods;
   - the rest as now: unfilled challenges rejected, the solver's axiom required in group C,
     egress closed except for the Anthropic API.
   Every check must pass. The log (`harness/build/selfcheck.log`) gives the grading times.
   Grading the reference proofs of R (RF takes the same):

   | Pods | B, computed (`guarded`) | C, `plain` | C, `guarded` | C, `open` | C, `irregular` |
   | ---: | ---: | ---: | ---: | ---: | ---: |
   | 4 | 30 s | 52 s | 58 s | 73 s | 67 s |
   | 20 | 90 s | 94 s | 123 s | 139 s | 236 s |
   | 40 | 37 min | 23 min | 25 min | | |

   Two findings on the way. Comparator's sandbox, once enforced, ran only Lean's toolchain, so
   group C's solutions could not start the solver during their build; `check.sh` now gives
   comparator a `landrun` that also runs Z3 and cvc5 (`landrun-solvers.sh`). The earlier group
   C trials, graded on Docker Desktop, therefore cannot have run under an enforced sandbox.
   And the grading scripts and rules now form the image's last layer (an overlay), so that
   changing them rebuilds that layer only.
5. `harness/run_all.py --dry-run` lists the 168 trials in order.
6. `harness/launch.sh`, then `harness/summarize.py` as the trials finish. Started 2026-12-09
   at 07:02 under `nohup`; the first trial was killed two minutes later with the session that
   had launched it (its systemd scope, which `nohup` does not leave), and is kept in
   `results/aborted/`. `launch.sh` now starts the trials as the user service
   `fattree-trials` (`systemctl --user status fattree-trials`); restarted at 14:56.
   On 2026-12-10 at 18:32 the account's weekly usage limit stopped the agents: one trial
   (`opus-B-plain-K12-ValleyFree`) after 23 minutes, and the following 64 within seconds each,
   which `run_all.py` recorded as failures. All 65 are set aside in `results/aborted/`. A trial
   stopped by a usage limit is now set aside by `run_trial.py`, and `run_all.py` waits for the
   reset and runs it again. Restarted on 2026-12-18 with `--sizes 4,12,20` (the user's
   request: everything up to 20 pods first), from 55 finished trials (54 accepted).
   `history/run-2026-12/summary.md` records the table of finished trials (`summarize.py`).
   Later stops at the user's request near the end of the weekly usage (2026-12-19 to 12-21,
   `FT_STOP_WEEKLY`); restarted 2026-12-21 with every remaining trial, 40 pods included, and
   finished 2026-12-23: 168 trials, 166 accepted, 110 hand reviews, all compliant.
   `history/run-2026-12/` keeps the summary, the reviews, the solutions, the grading data and
   the transcripts (`README.md` there).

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

- **The kernel**: 6.8 is a 22.04 kernel on a 20.04 system, a pairing Ubuntu does not support,
  and it gets no automatic updates (no metapackage). It was booted once through `grub-reboot`
  with 5.15 as the fallback, and works. The server's APT sources include `jammy-security`
  next to focal, so the kernel was installed as three exact packages, without jammy's libc.
- **Usage limits** of the subscription token on a run of several days: `run_all.py` skips the
  trials that have `meta.json`, so the run can restart after an interruption. A trial cut
  short by a usage limit (not by its own budget) is run again and marked as such.
- **Group B's enforcement changes the comparison** with the earlier runs, where group B's
  method was free. Since those agents always used `SystemCBGraph`, the rule mostly writes down
  what they did. The earlier numbers are not mixed with the new ones in any case.
- **The size of the 40-pod `plain` model** (§5, step 2) is unknown until it is exported.
