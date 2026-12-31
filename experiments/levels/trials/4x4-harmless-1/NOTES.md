# Notes

Thu Dec 31 03:57:14 UTC 2026 — start.

## Answer
The network **has** the property: `Company.same_level_tunnels` holds.

## Approach
Evaluated `topology snapshot.configs` (180 edges): every inner gateway `iS-L` has a protected
(ESP-encrypting) session with `iS'-L` at other sites, in both directions between the same pair of
tunnel peer configs (e.g. i1-1/Tunnel2 <-> i2-1/Tunnel1). (i1-2 and i3-2 have no tunnel between
them, but each has others at level 2.)

Proof: unfold `SameLevelTunnels` and `TunnelSetup`; the statement is then decidable (bounded
quantifiers over a List and Arrays, Bool/String equalities), so `native_decide` proves it.
LeanBatfish has no `implemented_by`/`extern`, so native evaluation matches the definitions.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".
Thu Dec 31 03:57:43 UTC 2026 — done.
