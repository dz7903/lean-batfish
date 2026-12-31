# Notes

date: Thu Dec 31 04:04:36 UTC 2026  (started Thu Dec 31 04:04:01 UTC 2026)

**Answer: the network does not have the property.** Proved: `Company.no_same_level_tunnels`.

## Approach
`SameLevelTunnels` asks, for every inner network `a`, for some `b` in `innerNetworks` with
`b.site ≠ a.site`, `b.level = a.level` and a tunnel set up between them. In `spec/Labels.lean`,
`i2-3` (site 2) is at level 17, and no other inner network uses level 17 (site 2 has no
level 3). So `i2-3` has no candidate `b` at all, and the property fails whatever the
configurations say (`LevelsShared` fails as well).

## Proof (solution/Solution.lean)
- `level17_only_site2`: every inner network at level 17 is at site 2, by `decide` (kernel, no
  `native_decide`).
- `no_same_level_tunnels`: instantiate the property at `⟨"i2-3", 2, 17⟩`, which contradicts the lemma.

## Status
Complete. `lake build solution.Solution` and `./check.sh` both pass ("Your solution is okay!").
Only the standard axioms are used.
