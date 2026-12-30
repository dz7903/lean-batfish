# Notes

date: Wed Dec 30 02:44:14 UTC 2026 — started.

## Approach
- `solution/Check.lean`: a Boolean checker `sameLevelCheck` that computes `topology configs` once
  and searches it (`tunnelCheck`), with soundness lemmas `tunnelCheck_sound` and
  `sameLevelCheck_sound` (checker = true → `TunnelSetup` / `SameLevelTunnels`), proved by unfolding
  `List.all`/`List.any`/`Array.any`.
- `solution/Solution.lean`: `same_level_tunnels := sameLevelCheck_sound _ _ (by native_decide)`.
- Running `native_decide` directly on the unfolded Prop was too slow (still going after more than 10 min,
  because the derived Decidable instance recomputes the topology inside nested quantifiers). The checker
  runs in under 1 s (137 configs, 504 peers, 3528 topology edges).

## Status
date: Wed Dec 30 02:59:07 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
Nothing remains.
