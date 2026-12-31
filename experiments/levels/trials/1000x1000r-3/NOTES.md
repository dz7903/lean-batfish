# Notes

- 2026-12-31 20:18 UTC start.

## Approach
`topology configs` is quadratic in ~11M peer configs: cannot be evaluated. Instead:
1. Generic lemma: if two peer configs are in `peers configs` and satisfy the filter, their edge is in
   `topology configs` (no evaluation).
2. A local Boolean check `good s l`: some peer `(t,m)` of `i{s}-{l}` has `t ≠ s`, `m = l`, lists `(s,l)` back,
   and the two sessions between the two specific tunnel configs protect (computed only on those two configs).
3. `native_decide` that `good s l` for all sites/levels; soundness lemma `good s l → TunnelSetup ...`.
- 2026-12-31 20:22 UTC: data check passes for all 1M gateways (eval ~90s); soundness proof compiles with native_decide stubbed.
- 2026-12-31 20:23 UTC: DONE. `lake build solution.Solution` (~56s, mostly native_decide) and `./check.sh`
  pass ("Your solution is okay!"). Nothing remains.

## Pitfall
`rfl` / `congrArg` steps that make Lean unfold `innerGateway` or `innerAddress` inside larger goals hit
max recursion depth; small standalone `rfl` lemmas (`tunnel_kind`, `hostname_eq`, ...) fix that.
