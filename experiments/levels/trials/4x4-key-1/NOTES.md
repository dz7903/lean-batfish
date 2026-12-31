# Notes

date: Thu Dec 31 03:56:30 UTC 2026 — start

**Answer: the property does NOT hold** — proved `Company.no_same_level_tunnels`.

## Evidence
Evaluating `topology snapshot.configs` (180 edges): the only edges whose session `protects` are
between the outer gateways o1..o4. Every inner-gateway session fails phase 1 on `keyMatches`:
the plain-text pre-shared keys are not symmetric, e.g. i1-1 uses `key level1-1-2` toward i2-1 while
i2-1 uses `key level1-2-1` toward i1-1.

## Proof
- `i1_1_no_protect` (native_decide): every topology edge initiated by `i1-1` has `protects = false`.
- `no_same_level_tunnels`: instantiate the property at `⟨"i1-1", 1, 1⟩`; the edge `e` given by
  `TunnelSetup` is in the topology, initiated by i1-1, and protects — contradicting the lemma.

## Status
Complete; nothing remains.

date: Thu Dec 31 03:57 UTC 2026 — done; `./check.sh` reports "Your solution is okay!"
