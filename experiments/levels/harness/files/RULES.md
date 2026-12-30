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

`./check.sh` searches the folder's Lean files for these constructs, builds the solution, and runs
`comparator`, which checks that the solution states the same theorem as the challenge, proves it,
and uses only the axioms `propext`, `Quot.sound` and `Classical.choice`, plus the auxiliary axioms
that `native_decide` creates (`<decl>._native.native_decide.ax_<i>_<j> : decide p = true`).
