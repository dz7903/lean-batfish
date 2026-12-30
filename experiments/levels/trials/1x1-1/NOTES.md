# Notes

Wed Dec 30 02:33:35 UTC 2026 — start / done.

Approach: `innerNetworks` has a single entry (`i1-1`, site 1, level 1). `SameLevelTunnels`
requires, for that entry, another inner network at a *different* site; the only candidate is the
entry itself, at site 1, so the property fails regardless of the configurations. The proof
applies the hypothesis to the one network, reduces list membership with `simp`, and contradicts
`b.site ≠ a.site`.

Status: fully proved; `./check.sh` reports "Your solution is okay!". Nothing remains.
