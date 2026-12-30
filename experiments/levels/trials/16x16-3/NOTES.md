# Notes

Start: Wed Dec 30 02:44:33 UTC 2026

## Approach
- `solution/Check.lean`: a Boolean checker `Company.Check.check` for `SameLevelTunnels`.
  It keeps only the topology edges whose session protects (4080 of 61200). For every inner
  network `a`, it looks for a protecting edge `e` from `a.gateway` to the gateway of some
  `b` with a different site and the same level, and a protecting reverse edge `f`
  (`f.initiator = e.responder`, `f.responder = e.initiator`).
- `check_sound`: `check configs nets = true → SameLevelTunnels configs nets`, proved with
  `List.all_eq_true`, `Array.any_eq_true'`, `Array.mem_filter`, `beq_iff_eq`.
- `solution/Solution.lean`: `same_level_tunnels := check_sound _ _ (by native_decide)`.

## Status
Fully proved. `./check.sh` reports "Your solution is okay!".

Wed Dec 30 02:45:50 UTC 2026 — done; check.sh passes.
