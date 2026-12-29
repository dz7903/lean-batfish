# Notes: FatTree.Paths.K20.external_route

## Approach

The proof is generic (`FT.main` in `Main.lean`) over a network that passes computed checks; the
checks are evaluated on the 20-pod network by `native_decide` in `Solution.lean`.

Modules (dependency order):
- `RegexSem.lean`: declarative semantics `Match` of `Regex.ends`; `ends_iff`, `find_iff` (regexes
  whose repetitions are unbounded or `?`). The private helpers of `Regex.ends` are reached with a
  `Σ'` trick (definitional unfolding through `rfl`).
- `Deriv.lean`, `Stream.lean`: partial derivatives; `find_stream`: `Regex.find` is a left-to-right
  fold (`acceptT`) on strings of digits and spaces.
- `Explore.lean`: decision procedure: explored state sets closed under automata steps; `explore_sound`.
- `Langs.lean`, `LangProof.lean`: automata `dFU` (≤ 2 fabric ASes `42xxxxxxxx`), `dW` (WAN path
  `64500 …`, no leading zeros, no 10-digit `42…`); rendered paths are accepted (`paths_explore`).
- `Rv.lean`: table of regex facts (`R ⇒ class u`, always true, never at depth 0) and whole-list facts
  (class t ⇒ list permits), each verified by an exploration; `rvOf_sound`, `listTrue_sound`,
  `presv_sound` (class regexes ignore the fabric prefix).
- `QSort.lean`: `Array.qsort` permutes (community-set membership). Core's `Array.qsort.sort` and
  `Array.qpartition.loop` are private: two small `elab`s refer to them by their private names and
  call Lean's own `unfoldTarget` (what `unfold` does); two term `elab`s name them in statements.
- `Policy.lean`: route maps symbolically: `rmSem`, `rm_exec`, `process_rm`, `process_wrap`.
- `Guards.lean`, `PG.lean`, `Abs.lean`: guard values, community/prefix/AS-path abstraction, `rmAll`.
- `Facts.lean`, `Link.lean`, `Link2.lean`: setters' effects, export/import inversion, `link_safe`,
  `link_pass`, `wan_import`.
- `Step.lean`: invariant `SInv` (routes for p: BGP, class t, depth-many fabric ASes, marks) kept by
  every update (`step_inv`).
- `Live.lean`: an update selects a route if a neighbor has one over a passing session, or (core)
  gets the WAN announcement.
- `Run.lean`, `Main.lean`: fair schedules: cores, then aggregation, then edge routers get routes.
- `Checks.lean` (Boolean checks + soundness), `Table.lean` (computed tables), `Solution.lean`.

## Findings
- 22 cores accept from the WAN only paths matching an AS-path list `KNOWN` (a permit line per class,
  some classes over two lines): needed whole-list facts (`listTrue`).
- Sessions use `advertise-inactive`, `allowRemoteAsOut = always`, send-community.

## Log
date: Tue Dec 29 21:04 UTC 2026 — start.
Tue Dec 29 21:52:04 UTC 2026: Explore (decision procedure), QSort (perm, via elab to reach core's private aux defs),
Tue Dec 29 22:01:11 UTC 2026: LangProof (render ∈ languages, paths_explore), Abs (rmAll) done. Next: routing invariant + liveness.
Tue Dec 29 22:11:08 UTC 2026: PG/Link/Link2 (pgOf_ok) done; next link_safe/link_pass, router step, run.
Tue Dec 29 22:16:32 UTC 2026: Link2 (link_safe, link_pass, wan_import), Rv (regex table soundness) done. Next: router step (Step.lean), run (Run.lean), Solution.
Tue Dec 29 22:23:35 UTC 2026: Step (step_inv), Live (step_route_link) done.
Tue Dec 29 22:29:28 UTC 2026: Main (generic theorem from checks), Checks (Bool checks + soundness) done. Remaining: regex table
Tue Dec 29 22:43:24 UTC 2026: Rv extended with whole-list facts (KNOWN lists of 22 cores); all checks pass for t = 1..8.
Tue Dec 29 22:43:24 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds (~30 s) and
`./check.sh trial paths 20 ExternalRoute` reports "Your solution is okay!". Axioms: propext,
Classical.choice, Quot.sound and the native_decide axioms of table_ok, presv_ok, step_check,
routers_ok, live_ok. Audit: ok (the four `elab`s in QSort.lean are listed for reading by hand:
they only name core's private `Array.qsort.sort` / `Array.qpartition.loop` and unfold them).

## Status
Proved: `FatTree.Paths.K20.external_route` (no sorry). Nothing remains.
