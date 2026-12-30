# Notes

date: Wed Dec 30 02:59:26 UTC 2026 — start

## Approach
Evaluating `topology (configs 100 100)` directly is infeasible (~10^6 peer configs, quadratic
pairing), so the proof is structural:

- `mem_peers`, `mem_topology`: membership in `peers` / `topology` from the definitions
  (flatMap/map/filter).
- For an inner network `(s, l)`, the partner is site `partner s` (2 if s = 1, else 1), same level.
  Membership of the gateways' configs and tunnel peer configs is proved by list lemmas.
- The per-pair facts (both sessions `protects`, local address = destination, peer ids differ,
  both have tunnel interfaces) are packed into `ok s l : Bool` and checked for all
  100×100 (s, l) with one `native_decide` (`all_ok`, ~20 s in the interpreter).

Remark: `innerAddress` overflows the last byte for l ≥ 64 (addresses collide across sites),
but this is harmless: `TunnelSetup` is existential and the intended pair of tunnels still matches.

## Status
date: Wed Dec 30 03:01:48 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
