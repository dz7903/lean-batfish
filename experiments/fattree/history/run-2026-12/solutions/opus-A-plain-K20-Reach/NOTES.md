# Notes: FatTree.Plain.K20.reach

- Sat Dec 19 06:54 UTC 2026: start. Reading the semantics and the library.

## Approach
Liveness by distance to `edge0_0` (0..4), on top of per-router invariants kept by every update
(`System.run_invariant_adm`):
- `Inv`: dst routes in the main RIB are base routes or BGP best paths; every BGP best path for
  dst has an AS path of single ASes with `asDist(a_i) + i + 1 ≤ length` ("Good"), length ≥ the
  router's distance, empty communities, and at `edge0_0` it is the originated (nonRouting) route.
- `AllFwd` (library `step_fwd`).
Stages: Res (link next hops resolve, edge0_0 holds its connected dst route) eventually;
Stage d: routers at distance d select a dst route and all their dst best paths have length d.
Network facts are checked by `native_decide` in `Checks.lean` (fast: ~3s).
`PolicyLemma.lean`: the export policies accept every route unchanged.
- 07:15: Checks.lean (native_decide), PolicyLemma, Lemmas (export/import shapes, exports_from,
  cands_from, localBest), Dynamics (eventually_step), Facts (checks as Props) all compile.
  Next: Main.lean (invariant preservation, stages), Solution.lean.
- 07:21: **Proved.** `lake build experiments.fattree.runs.trial.Solution` succeeds and
  `./check.sh trial plain 20 Reach` reports "Your solution is okay!" (audit ok; axioms: the
  standard three plus native_decide's).

## What is where
- `Checks.lean`: Bool checks on the network evaluated by `native_decide` (router/session shapes,
  distances read off AS numbers, `edge0_0` = index 300 originates dst). `dist`/`asOfR` are made
  `irreducible` afterwards: otherwise elaboration/`simp`/`rw`'s `rfl` try to evaluate the network
  and hit max recursion depth.
- `Facts.lean`: the checks as structures `RouterFacts`, `LinkFacts`, `originFacts`.
- `PolicyLemma.lean`: the export policies (`If Call(common) then ExitAccept else ExitReject`,
  common = `ReturnTrue`) return the route unchanged and accepted.
- `Lemmas.lean`: export/import shapes, `exports_from`, `exports_mem'` (advertise-inactive),
  `cands_from` (library version keeping the redistribution policy), `localBest_network`,
  `cands_originated`.
- `Dynamics.lean`: `eventually_step` (eventually-always transfer through one update under a fair
  schedule).
- `Main.lean`: `Inv`/`Pre` invariant, `cand_dst` (analysis of dst candidates), `Res`, `Stage`,
  `stage0_update`, `stageS_update` (dominance via `selectBgp_dominant`).
- `Solution.lean`: assembles Res → Stage 0 → … → Stage 4.
