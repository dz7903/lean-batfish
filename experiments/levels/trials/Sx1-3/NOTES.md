# Notes

Start: Wed Dec 30 02:46:15 UTC 2026

## Approach
General proof (sites arbitrary). For inner gateway at site s (level 1) pick t = (if s = 1 then 2 else 1).
Exhibit edges e (i_s Tunnel t -> i_t Tunnel s) and f (reverse) in `topology`, show sessions protect.
Key ingredients: injectivity of `innerName` (via `Nat.toList_repr`, `Nat.ofDigitChars_ten_toDigits`),
`NameMap.find?` on a mapped list with injective keys.

## Status
Done: Wed Dec 30 02:49:17 UTC 2026 — `Company.same_level_tunnels` fully proved; `./check.sh` passes
("Your solution is okay!").

Structure of `solution/Solution.lean`:
- `repr_inj`, `innerName_inj`: hostnames are injective in the site.
- `find_map`, `pol`: the IKE policy lookup `TO-i<t>-1` on gateway `i<s>-1` returns the policy for t.
- `sess`: the session i_s -> i_t protects (after rewriting lookups and generalizing the shared key,
  the residual closed goal is discharged by `native_decide`).
- `mem_configs`, `mem_peers`, `mem_topology`: the two edges are in `topology`.
- Main theorem: b = inner network of site t = (if s = 1 then 2 else 1).
Nothing remains.
