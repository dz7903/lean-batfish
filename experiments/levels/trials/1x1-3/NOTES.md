# Notes

Started: Wed Dec 30 02:41:53 UTC 2026

## Approach
`innerNetworks` has a single entry (`i1-1`, site 1, level 1). `SameLevelTunnels` requires, for that
entry, another inner network at a *different site*; the only candidate is itself, at site 1, so the
property fails regardless of the router configurations. The proof instantiates the hypothesis at
the single entry and derives `1 ≠ 1`. No `native_decide` needed.

## Status
Proved completely; `./check.sh` passes.

Wed Dec 30 02:42:08 UTC 2026 — done.
