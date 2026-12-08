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

`./check.sh <trial> <policy> <k> <Name>` searches the folder's Lean files for these constructs, builds the
solution, and runs `comparator`, which checks that the solution states the same theorem as the
challenge, proves it, and uses only the axioms `propext`, `Quot.sound` and `Classical.choice`,
plus the auxiliary axioms that `native_decide` creates (`<decl>._native.native_decide.ax_<i>_<j> :
decide p = true`), and, if `crush` is available, `Crush.crushSorry`.
