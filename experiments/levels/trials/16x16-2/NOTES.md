# Notes

Started: Wed Dec 30 02:39:53 UTC 2026

## Approach
- `solution/Check.lean`: a Boolean checker `Company.Sol.check configs nets` that computes
  `topology configs` once. For each inner network `a`, it looks for an edge `e` that starts at
  `a.gateway` and protects, a reverse edge `f` (same peer pair, swapped) that protects, and a
  net `b` at another site with the same level whose gateway is `e.responder.host`.
  `check_sound` proves `check = true → SameLevelTunnels`, generic in Site and Level.
- `solution/Solution.lean`: `check snapshot.configs innerNetworks = true` by `native_decide`
  (about 4 s), then `same_level_tunnels` follows from `check_sound`.
- Sanity check (scratch file, since deleted): with i2-1 relabelled to level 2, the checker
  returns false; with the real labels, it returns true.

## Status
Wed Dec 30 02:40:55 UTC 2026: fully proved; `./check.sh` reports "Your solution is okay!".
Nothing remains.
