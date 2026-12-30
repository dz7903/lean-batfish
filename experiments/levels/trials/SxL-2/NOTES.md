# Notes
- date: Wed Dec 30 02:41 UTC 2026 — start.
Approach: for inner network (s,l), take b = (t,l) with t another site; show the two tunnel peers
(s,l)/Tunnel t and (t,l)/Tunnel s form edges both ways in `topology`, with concrete sessions that protect.
Address collisions (UInt32 wrap, levels ≥ 65) only add edges; TunnelSetup is existential, so harmless.

## Status
- date: Wed Dec 30 02:45 UTC 2026 — DONE. `./check.sh` passes ("Your solution is okay!"), no native_decide used.
- `Names.lean`: `innerName_inj` (via `Nat.repr_injective` from Std).
- `Session.lean`: `find_map`, `innerPolicy` (policy lookup), `innerSession` (session protects).
- `Solution.lean`: `innerEdge_mem` (edge in topology), main theorem with t = (if s = 1 then 2 else 1).
