# Notes

Started: Thu Dec 31 04:05:28 UTC 2026

## Answer
The property **holds**: `Company.same_level_tunnels` is proved in `solution/Solution.lean`.

## Approach
- `tunnelSetupB` / `sameLevelTunnelsB`: Boolean versions of `TunnelSetup` / `SameLevelTunnels`
  (with `Array.any` / `List.all` / `List.any`), each with a soundness lemma (Bool = true → Prop).
- The Boolean check on `snapshot.configs` and `innerNetworks` is discharged by `native_decide`.

Exploration (#eval in a scratch file outside the project): every inner gateway has at least two
same-level tunnels to other sites. The only same-level pair without a set-up tunnel is
i1-2 / i3-2, which the property allows (each still has tunnels to two other sites).

## Status
Done. `./check.sh` passes: "Your solution is okay!".
Finished: Thu Dec 31 04:06:04 UTC 2026
