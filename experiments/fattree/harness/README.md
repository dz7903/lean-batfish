# Harness of the fat-tree agent experiment

Runs one agent per trial in an isolated container of its group's image and grades the result.

| File | What it does |
| --- | --- |
| `workspace.sh A\|B\|C` | assembles a group's workspace in `build/ws-<group>/` from the committed repository (`git archive HEAD`), and its grading scripts and rules in `build/overlay-<group>/` |
| `Dockerfile` | a group's image: Lean v4.36.0, Claude Code, comparator, lean4export, landrun, the workspace prebuilt (the models of every policy included), then the overlay as the last layer (changing the scripts or the rules rebuilds only that layer); Z3 and cvc5 for group C |
| `build-images.sh` | the two steps above for each group (the images in parallel), and the proxy's image |
| `proxy/` | the allowlist proxy, the trials' only way out (to `api.anthropic.com`) |
| `files/` | what agents get besides the workspace: `check.sh` and `audit.sh` (grading), `RULES.md`; for groups B and C also `RULES-b.md` (appended) and `uses-cbgraph.sh`; for group C also `RULES-c.md` (appended), `uses-solver.sh` and `landrun-solvers.sh` |
| `prompt.py` | the instructions; the groups' differ in the paragraphs on the library |
| `run_trial.py` | one trial: agent, budget, collection to `runs/<id>/`, grading to `results/<id>/` |
| `run_all.py` | the trials in order (group × policy × property × size), with the skip rule; `--dry-run` lists them |
| `launch.sh` | `run_all.py` detached from the terminal, log in `results/main.log` |
| `summarize.py` | the trials' data as a Markdown table, with the hand review's verdict (`results/<id>/review.md`) for groups B and C |
| `selfcheck.sh` | checks before any trial: grading rejects what it must, and egress is closed |

## A trial

The agent's container is on a Docker network without a route out; the proxy lets it reach only
the Anthropic API. It gets the prompt on stdin and the tools Bash, Read, Edit, Write, Glob and
Grep. The trial ends when the agent stops, at the time limit or at the token limit. The
agent's folder is then copied out and graded in a fresh container of the same image, without
network: `check.sh` runs the audit of `RULES.md`, then `comparator`, which checks that the
solution states the challenge's theorem and proves it from the permitted axioms; for groups B
and C, `uses-cbgraph.sh` then checks that the theorem depends on a CB-graph theorem, and for
group C, `uses-solver.sh` that it depends on the solver's axiom.

comparator builds the challenge and the solution in a `landrun` sandbox (Landlock), which needs
Linux 5.19 or later: on an older kernel `landrun` turns the sandbox off without failing. In
group C the sandbox may also run Z3 and cvc5 (`landrun-solvers.sh`), which `crush` starts
during the build.

## Grading by group

| | Group A | Group B | Group C |
| --- | --- | --- | --- |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice`, `native_decide`'s | the same | the same and `Crush.crushSorry` |
| The audit forbids | `sorry`, `axiom`, `implemented_by`, `extern`, `csimp`, `unsafe`, code run at build time | the same | the same; naming `Crush.crushSorry` or extending `crush`; the finite-list invariant (`KeepsBlock`, `step_block`, `blockRouterCheck`, ...) |
| Also required | | the theorem depends on a CB-graph theorem; a hand review against `RULES-b.md` | the same, and the proof uses the solver; a hand review against `RULES-b.md` and `RULES-c.md` |

## Commands

See `../README.md`. The scripts' argument `policy` is the network, `tenants`. A trial's id is
`<prefix><model>-<group>-tenants-K<k>-<Name>`; one whose `results/<id>/meta.json` exists is skipped.
Running a trial needs `CLAUDE_CODE_OAUTH_TOKEN` or `ANTHROPIC_API_KEY` in the environment.
