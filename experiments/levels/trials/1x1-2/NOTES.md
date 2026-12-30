# Notes

Wed Dec 30 02:37:09 UTC 2026  — started 02:36:51 UTC; done.

## Approach
`Company.innerNetworks` has a single entry, `⟨"i1-1", 1, 1⟩`. `SameLevelTunnels` asks every
inner network `a` for some `b` in the list with `b.site ≠ a.site`. The only candidate is `a`
itself, so the requirement fails no matter what the configurations say (the same as
`LevelsShared` failing). The proof never looks at `snapshot.configs`.

## Status
Proved fully (`solution/Solution.lean`). `./check.sh` passes. No `native_decide` needed.
