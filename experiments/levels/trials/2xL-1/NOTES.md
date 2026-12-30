# Notes

Start: Wed Dec 30 02:34:45 UTC 2026

## Approach
Proof for every `levels`, with no `native_decide` (since `levels` is a variable, there is nothing finite to evaluate).
- `session_protects`: for two `gateway`s that each have one tunnel to the other (any hostnames,
  addresses and tunnel numbers, keys equal, a profile whose ESP encrypts), `simp` works out the session and shows it protects.
- `mem_peers` and `mem_topology`: lemmas saying when an edge is in `topology`, unfolding `flatMap` and `filter`.
- `tunnelSetup_pair`: puts these together into `TunnelSetup`. The two peer ids differ by name
  (`Tunnel2` and `Tunnel1`), so the hostnames never have to be compared.
- Main theorem: with 2 sites, `otherSites 2 s` reduces to the other site, so `innerGateway 2 s l`
  is exactly such a gateway. For site 1 pick site 2 and for site 2 pick site 1, at the same level.
  When `l >= 64`, addresses collide, which only adds edges to the topology; the property is an
  existential, so the extra edges don't matter.

## Status
Done: `./check.sh` reports "Your solution is okay!".
Wed Dec 30 02:36:32 UTC 2026 — finished
