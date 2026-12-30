# Notes

Start: Wed Dec 30 02:59:26 UTC 2026

## Approach
- `solution/Check.lean`: `check`, a Bool function that computes `topology configs` once, keeps
  the edges whose session protects, and for each inner network searches an edge to a same-level
  gateway at another site plus the reverse edge. `check_sound` proves
  `check configs nets = true → SameLevelTunnels configs nets` (simp + obtain).
- `solution/Solution.lean`: `same_level_tunnels := check_sound _ _ (by native_decide)`.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".

Wed Dec 30 03:00:53 UTC 2026: done.
