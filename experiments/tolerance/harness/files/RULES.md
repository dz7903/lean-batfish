# Rules for solutions

A solution:

- contains no `sorry` and declares no `axiom`;
- uses no `implemented_by`, `extern` or `csimp` attribute, no `unsafe` declaration, and no
  `opaque` definition with an implementation;
- does not change options that affect checking: `debug.*` and `trust`;
- runs no code at build time that could change the environment: no `#eval`, `run_cmd`,
  `run_elab`, `run_meta`, `addDecl`, `addAndCompile`, `modifyEnv` or `setEnv`;
- may use `decide` and `native_decide`;
- may raise `maxHeartbeats` and `maxRecDepth`.
- if `crush` is available, may use it, with the solver trusted or its proof checked; it does not
  name the axiom `Crush.crushSorry` (through which a trusted solver's answer enters), add
  translations, lowerings or replay rules to `crush` (`crush_lower`, `crush_translate`,
  `register_replay_rule` and the like; `crush_unfold` is allowed), or set
  `crush.additionalArgs`.

## The definition

The challenge leaves `tolerance` to define. Your `Solution.lean` defines it, with the same
name and type, as a number that Lean computes: `#eval` must print it. A numeral is the
simplest; a computation on the network is fine too. A definition that only says "the largest
number of failed links the network tolerates" without giving it (through `Classical.choice`,
`Nat.find` on an undecided proposition and the like) is not accepted.

## Checking

`./check.sh <trial> <assignment> <k>` searches the folder's Lean files for the constructs
above, builds the solution, and runs `comparator`, which checks that the solution defines
`tolerance` with the challenge's type, states the same two theorems as the challenge
(`tolerates` and `not_more`), proves them, and uses only the axioms `propext`, `Quot.sound` and
`Classical.choice`, plus the auxiliary axioms that `native_decide` creates
(`<decl>._native.native_decide.ax_<i>_<j> : decide p = true`), and, if `crush` is available,
`Crush.crushSorry`. It then checks that `#eval` prints `tolerance` (`./value.sh`).
