# Notes

Started: Wed Dec 30 02:45:02 UTC 2026

## Approach
Direct symbolic proof (no native_decide), for every `levels`:
- `mem_topology`: a generic lemma — a static peer of a config in `C` and a peer at its
  destination address on another config in `C` (different PeerId, same tunnel-ness) give an
  edge of `topology C` with `session ic rc i r`.
- `inner_peers`: with 2 sites, each inner gateway has exactly one peer config.
- `inner_session`: the session between `i{s}-{l}` and `i{t}-{l}` protects (closed by `simp`;
  keys match since `min/max` commute).
- `same_level_tunnels`: case on site 1/2, partner is the same level at the other site.

Remark: `innerAddress` overflows its octet for levels ≥ 64 (e.g. i1-(l+64) has the address of
i2-l), which adds extra topology edges, but those do not prevent the intended tunnel pair, so
the theorem holds for all `levels`.

## Status
Proved completely; `./check.sh` passes.
Wed Dec 30 02:46:26 UTC 2026
