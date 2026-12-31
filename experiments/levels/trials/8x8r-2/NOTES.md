# Notes

date: Thu Dec 31 20:12:25 UTC 2026 — start.

## Approach
- `tunnelB` / `checkB`: Boolean versions of `TunnelSetup` / `SameLevelTunnels`, taking the IPsec
  topology (`topology configs`) as an argument so it is computed once.
- `tunnelB_sound`, `checkB_sound`: proved soundness (Bool check = true → Prop), using
  `Array.any_eq_true'`, `List.all_eq_true`, `List.any_eq_true`.
- `same_level_tunnels := checkB_sound _ _ (by native_decide)`.

Exploration (`#eval`, outside the solution) showed the topology has 6792 edges and that every
one of the 64 inner networks has a same-level tunnel to another site.

## Status
date: Thu Dec 31 20:13:27 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
Nothing remains.
