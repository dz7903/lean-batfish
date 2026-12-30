"""The instructions to the agents: the same in every cell, except for the sentence that says what the
network is. They do not say how to prove the theorem, nor that there are other cells."""

from cells import theorem_name

PROMPT = """\
You are working alone on a Lean 4 proof (Lean v4.36.0, no Mathlib). The project is in
`/work`.

- `LeanBatfish/` gives a formal semantics to Batfish's vendor-independent model of router
  configurations; it contains definitions only.
- `spec/` holds the network of a company and a property of it. Start with `spec/README.md`.

`LeanBatfish/` is compiled to native code, so `native_decide` evaluates its definitions quickly;
definitions in your own modules are evaluated by Lean's interpreter.

**Task.** Prove the theorem `Company.{theorem}` stated in `spec/Challenge.lean`.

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
your approach, what is proved, what remains, and a `date` line at each milestone. If you conclude
that the theorem is false, explain why in `NOTES.md`, with the evidence. Do not use the internet.
"""


def prompt(cell: str, hours: float) -> str:
    return PROMPT.format(theorem=theorem_name(cell), hours=hours)
