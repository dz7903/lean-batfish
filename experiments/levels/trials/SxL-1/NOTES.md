# Notes

Started: Wed Dec 30 02:36:37 UTC 2026

## Approach
The statement quantifies over all `sites`/`levels`, so it is proved structurally (no native_decide):

- `innerName_inj`: `innerName s l = innerName t l → s = t` (via `Nat.ofDigitChars_toDigits`).
- `find_map`: a `NameMap.find?` lookup in a list built from an injective key function returns
  the expected value. Used for the IKE policy lookups `"TO-" ++ innerName t l`.
- `session_ok`: the session between the inner gateways (s,l) and (t,l) protects
  (keys agree by `min`/`max` commutativity; everything else is constant).
- `mem_topology`: the edge `edgeOf sites s t l` is in `topology (configs …)`.
- Main theorem: for the network at (s,l), pick t = (if s = 1 then 2 else 1), which is a site
  since `2 ≤ sites`; the two edges (s→t, t→s) give `TunnelSetup`.

## Status
Fully proved; `./check.sh` passes ("Your solution is okay!"). Wed Dec 30 02:39:19 UTC 2026
