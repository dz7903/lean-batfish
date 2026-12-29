# Notes — Company.Policies.K4.external_route

- date: Tue Dec 29 20:55:56 UTC 2026 — start.
- date: Tue Dec 29 21:16:09 UTC 2026 — pilot of one case proved by link_classes (~70 s); all 48 cases building; Main proved.

## Approach
`ReachSpec` (LeanBatfishLib/Smt/Reach), one spec per case `(d, t, s)` (`specOf [c]`, Spec.lean):

- interfaces `I (tier, d, t, s)`: BGP route, prefix in class d (block + lengths), AS path in class t only
  (the 4 class regexes, `Regex.find`), service s only (community membership), 65003:1, 65000:1 iff below the
  gateways, no NO_EXPORT/NO_ADVERTISE, and the AS path's shape by tier (`Re.path`: routers above, then
  64500, then ASes < 4200000000).
- `M`: the announcement, same facts with no marks and the gateway's path shape.
- `delivers` (Table.lean): a literal table of the open links per case, computed outside the proof by running the
  transfers on sample routes (allowed: the solver checks the claim). Routes go only down: gw → hub → dist → br.
- `link_classes` proves each case's table (Cases_d_t.lean, 3 cases per file, so lake builds them in parallel).
- Main.lean: `case_stable` from `ReachSpec.eventuallyStable` (CB-graph via PrefixProof); structural facts
  by native_decide (netOk, baseIn, gateways = 28..31, branches = 0..15, reachability in ≤3 hops for all cases).
- Solution.lean: dispatch on the 48 cases.

## Status
See dated lines above.
