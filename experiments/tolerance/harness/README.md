# Harness of the fault-tolerance agent experiment

Runs one agent per trial in an isolated container of its group's image and grades the result.
It is the fat-tree experiment's harness (`experiments/fattree/harness/`), changed for a
challenge that has a definition to fill in and two theorems.

| File | What it does |
| --- | --- |
| `workspace.sh A\|B\|C` | assembles a group's workspace in `build/ws-<group>/` from the committed repository (`git archive HEAD`); the generator, the answers and the reference proofs stay out |
| `Dockerfile` | a group's image: Lean v4.36.0, Claude Code, comparator, lean4export, landrun, the workspace prebuilt (the six models included); Z3 and cvc5 for group C |
| `build-images.sh` | the two steps above for each group, and the proxy's image |
| `proxy/` | the allowlist proxy, the trials' only way out (to `api.anthropic.com`) |
| `files/` | what agents get besides the workspace: `check.sh`, `audit.sh` and `value.sh` (grading), `RULES.md`; for group C also `RULES-c.md` (appended) and `uses-solver.sh` |
| `prompt.py` | the instructions; the groups' differ in the paragraphs on the library |
| `run_trial.py` | one trial: agent, budget, collection to `runs/<id>/`, grading to `results/<id>/` |
| `run_all.py` | the trials in order (group × assignment × size), with the skip rule; `--dry-run` lists them |
| `launch.sh` | `run_all.py` detached from the terminal, log in `results/main.log` |
| `summarize.py` | the trials' data as a Markdown table |
| `refsolution.sh` | the reference proof of a network as a solution folder |
| `selfcheck.sh` | checks before any trial: grading rejects what it must, accepts the reference proofs, and egress is closed |

## A trial

The agent's container is on a Docker network without a route out; the proxy lets it reach only
the Anthropic API. It gets the prompt on stdin and the tools Bash, Read, Edit, Write, Glob and
Grep. The trial ends when the agent stops, at the time limit or at the token limit. The
agent's folder is then copied out and graded in a fresh container of the same image, without
network. `check.sh` runs:

1. the audit of `RULES.md` (`audit.sh`);
2. `comparator`, with `tolerance` as a definition the solution fills in (`definition_names`)
   and the two theorems `tolerates` and `not_more`: the solution must define `tolerance` with
   the challenge's type, state both theorems as the challenge does, and prove them from the
   permitted axioms;
3. `value.sh`: `#eval` must print `tolerance`. The two theorems determine the number, so a
   solution that passes has the right one; this step only refuses a definition that does not
   give it (by `Classical.choice`, say);
4. for group C, `uses-solver.sh`: the proof of `tolerates` depends on the solver's axiom.

`run_trial.py` records the number `value.sh` prints in `meta.json`, next to the one the
generator computed (`answers.json`); a difference would be a fault of the generator.

## Grading by group

| | Groups A and B | Group C |
| --- | --- | --- |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice`, `native_decide`'s | the same and `Crush.crushSorry` |
| The audit forbids | `sorry`, `axiom`, `implemented_by`, `extern`, `csimp`, `unsafe`, code run at build time | the same; naming `Crush.crushSorry` or extending `crush`; the finite-list invariant (`KeepsBlock`, `step_block`, `blockRouterCheck`, ...) |
| Also required | `#eval` prints `tolerance` | the same; the proof of `tolerates` uses the solver; a hand review against `RULES-c.md` |

The reference proof is symbolic and needs the SMT library, so the self-check grades it in
group C's image only. Groups A and B's images share the grading scripts, but for the solver's
axiom and the rules on the method.

## Commands

From `experiments/tolerance/`, with the repository committed and `external/lean-crush` checked
out:

```sh
harness/build-images.sh                  # or: harness/build-images.sh C
harness/selfcheck.sh 4 12                # all groups and assignments; GROUPS_="C" ASSIGNMENTS_="light" for some
harness/run_all.py --dry-run             # every trial of the design
harness/run_all.py --groups C --assignments light --sizes 4,12 --dry-run
harness/launch.sh --groups C --assignments light --sizes 4,12
harness/run_trial.py opus C light 4      # one trial, in the foreground
harness/summarize.py
```

Running a trial needs `CLAUDE_CODE_OAUTH_TOKEN` or `ANTHROPIC_API_KEY` in the environment.
`FT_CPUS` and `FT_MEMORY` set the containers' limits (6 and `20g`). A trial whose
`results/<id>/meta.json` exists is skipped; `--prefix run2-` starts a second repetition.

A trial's id is `<prefix><model>-<group>-<assignment>-K<k>`. The images are
`lean-batfish/tol-group-a`, `-b` and `-c`; the proxy (`lean-batfish/ft-proxy`) and the trials'
network (`ft-internal`) are those of the fat-tree experiment.
