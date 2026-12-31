# Notes
- date: Thu Dec 31 03:52:58 UTC 2026 — start.
- Answer: `no_same_level_tunnels` holds. `innerGroup 3 2 = "GROUP5"`, all other gateways use
  GROUP14 only, so `i3-2` never matches an IKE proposal: no session from it protects.
- Approach: `native_decide` checks a per-config invariant `good` over `configs 100 100`
  (cheap: 10100 configs); a structural lemma shows edges of `topology` initiated by `i3-2`
  never protect, given the invariant.
- date: Thu Dec 31 03:54:54 UTC 2026 — DONE. `Company.no_same_level_tunnels` proved in `solution/Solution.lean`;
  `./check.sh` reports "Your solution is okay!". Nothing remains.
