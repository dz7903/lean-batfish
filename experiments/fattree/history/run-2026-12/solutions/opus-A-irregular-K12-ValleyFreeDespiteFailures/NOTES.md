# Notes: FatTree.Irregular.K12.valley_free_despite_failures

Start: Sat Dec 19 04:32 UTC 2026
Done:  Sat Dec 19 04:50 UTC 2026. `./check.sh trial irregular 12 ValleyFreeDespiteFailures` passes
("Your solution is okay!"). Nothing remains to prove.

## Approach

**Safety (valley-free), `Safety.lean`.** The per-router invariant `Inv i x`:
`KeepsBlock blk (Uf i) x` (block = the destination prefix; LeanBatfishLib `step_block`) and
`AllFwd x` (`step_fwd`). `Uf i` is the set of routes for the destination router `i` can ever
hold. It is computed in `Defs.lean` as a fixpoint of what routers originate, redistribute and
send/import over each session. `run_invariant_adm` makes the invariant hold at every time,
whatever the schedule. Stale reads on failed links are covered, because every state ever read
satisfies it. Every route of every `Uf i` is checked valley-free by evaluation (`vfOK`).

**Reach, `Step.lean`, `Live.lean`, `Main.lean`.**
- `Good x`: some BGP best path for the destination (protocol bgp/ibgp).
- `Post j x`: the main RIB was built by an update, so it contains the router's connected routes.
  Together with `AllFwd`, this resolves next hops on the router's /31 links.
- `recv`: if router `j` reads a Good neighbor over a session that passes (`passB`), and its own
  state satisfies Post, then its update is Good. `passB` is computed: every BGP route in the
  neighbor's `Uf` is exported, imported, and has a resolvable next hop. Every session advertises
  inactive routes (`advOK`), so best paths are always sent.
- `orig`: `edge0_0` becomes Good after an update (it redistributes its connected /24).
- `best_proto`: every best path for the destination is a BGP route. Candidates come from
  redistribution or import, not from announcements or aggregates.
- `ev_of_updates`: if every update after `t0` establishes a property, it holds from some time on
  (liveness). Fresh links and fresh self-reads give `good_link` and `good_e00`. Self-links
  never fail because no router has a session with itself (`noSelfLinks`).
- Paths: each edge router other than `edge0_0` gets 6 pairwise link-disjoint passing paths from
  `edge0_0`, one per aggregation router of its pod (`pathsTo`, checked by `edgesOK`). The
  17 missing core links still leave a common core in every group. `pigeon`: at most 5 failed
  links (in both directions) leave one path intact. `chain` propagates Good along it.

## Files
- `Defs.lean`: computations (`Uf`, `passB`, `pathsTo`, the checks).
- `Checks.lean`: `native_decide` proofs of the checks (all true).
- `Safety.lean`, `Step.lean`, `Live.lean`, `Main.lean`: the proof.
- `Solution.lean`: states the theorem and applies `Trial.main`.
