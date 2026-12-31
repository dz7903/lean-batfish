# Notes

Started: Thu Dec 31 03:55:43 UTC 2026

**Answer: the property does NOT hold** — proved `Company.no_same_level_tunnels`.

Approach: in `spec/Labels.lean`, inner network `i2-3` (site 2) has level 17, and it is the only
inner network at level 17 (all others have levels 1–16). So `SameLevelTunnels` fails at `i2-3`
regardless of the configurations: no `b` at another site has level 17. Proof is by `decide` on
the label list only (no evaluation of the configs, no `native_decide`).

Status: complete; `./check.sh` reports "Your solution is okay!".
Thu Dec 31 03:56:19 UTC 2026: done.
