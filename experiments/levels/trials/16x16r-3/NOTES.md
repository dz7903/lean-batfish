# Notes

- Start: Thu Dec 31 20:16:34 UTC 2026
- Approach: `solution/Check.lean` defines a Boolean checker `Company.Check.check` (computes
  `topology configs` once, then for each inner network searches for a same-level gateway at
  another site with a tunnel, via `Array.any` over the edges) and proves it sound
  (`check_sound : check configs nets = true → SameLevelTunnels configs nets`).
  `solution/Solution.lean` applies it with `native_decide` (29200 IPsec edges, 256 inner networks).
- Status: fully proved; `./check.sh` reports "Your solution is okay!".
- Done: Thu Dec 31 20:17:29 UTC 2026
