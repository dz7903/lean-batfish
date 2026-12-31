"""The instructions to the agents: the same in every cell, except that in the second part (networks with
a fault) the task is to prove one of two theorems. They do not say how to prove the theorem, nor that there are other cells."""

from cells import FAULTY, theorem_name

PROMPT = """\
You are working alone on a Lean 4 proof (Lean v4.36.0, no Mathlib). The project is in
`/work`.

- `LeanBatfish/` gives a formal semantics to Batfish's vendor-independent model of router
  configurations; it contains definitions only.
- `spec/` holds the network of a company and a property of it. Start with `spec/README.md`.

`LeanBatfish/` is compiled to native code, so `native_decide` evaluates its definitions quickly;
definitions in your own modules are evaluated by Lean's interpreter.

**Task.** {task}

**Your solution.**
- Write it in `solution/`. The module `solution.Solution` (file `solution/Solution.lean`) must state
  the theorem with the same name and the same statement, and prove it.
- It may import what the challenge imports and any library in the project, but not the challenge
  module.
- You may add other modules in the same folder.
- Do not change files outside it.
- The rules for proofs are in `RULES.md`.

**Checking.** `lake build solution.Solution` builds your solution; `./check.sh` checks it the way it
will be graded.

**Budget.** You have {hours:g} hours. Run `date` when you start. Keep `solution/NOTES.md` up to date:
your approach, what is proved, what remains, and a `date` line at each milestone. {otherwise} Do not use the internet.
"""


ONE = "Prove the theorem `Company.{theorem}` stated in `spec/Challenge.lean`."
EITHER = """Find out whether the network has the property, and prove your answer. `spec/Challenge.lean`
states two theorems: `Company.same_level_tunnels`, that it has the property, and
`Company.no_same_level_tunnels`, that it does not. One of them holds: prove that one, and leave the other
out of your solution."""


def prompt(cell: str, hours: float) -> str:
    if cell in FAULTY:
        return PROMPT.format(task=EITHER, hours=hours, otherwise="If you do not finish,\nsay in `NOTES.md` which one holds, with the evidence.")
    return PROMPT.format(task=ONE.format(theorem=theorem_name(cell)), hours=hours, otherwise="If you conclude\nthat the theorem is false, explain why in `NOTES.md`, with the evidence.")
