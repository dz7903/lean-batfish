# Notes

Wed Dec 30 03:06:41 UTC 2026 — started 03:05:56 UTC.

## Approach
- `solution/Check.lean`: a Boolean checker `Check.check configs nets`. It computes
  `topology configs` once (native code from LeanBatfish), and for each inner network `a`
  searches for an edge `e` initiated by `a.gateway` that protects, whose responder host is the
  gateway of some `b ∈ nets` at another site and the same level, and a reverse edge `f`
  (`f.initiator = e.responder`, `f.responder = e.initiator`) that protects.
  Searching from the edges instead of from `b` keeps it linear in the topology per network.
- `Check.check_sound`: `check configs nets = true → SameLevelTunnels configs nets` (general,
  proved by unfolding `List.all`/`Array.any`).
- `solution/Solution.lean`: `same_level_tunnels` = `check_sound` + `native_decide`.

## Status
Wed Dec 30 03:06:41 UTC 2026 — DONE. `lake build solution.Solution` succeeds (~4 s) and `./check.sh` reports
"Your solution is okay!". Nothing remains.
