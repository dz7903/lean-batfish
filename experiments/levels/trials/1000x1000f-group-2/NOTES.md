# Notes

- `date`: Thu Dec 31 04:01 UTC 2026 — start.
- Answer: `no_same_level_tunnels` holds. The inner gateway `i3-2` uses DH group GROUP5 in its only IKE
  proposal while every other gateway uses GROUP14, so `ikeCompatible` fails for every session it
  initiates; hence `i3-2` has no `TunnelSetup` with anyone.

## Proof (solution/Solution.lean) — complete
- `session_ike_none`/`protects_false`: if the initiator's only IKE proposal is GROUP5 and the
  responder's only one is GROUP14, `matchingIkeProposal` is `none`, so the session does not protect.
- `topo`: generic over the config array: any edge initiated by host `G.hostname` does not protect,
  given (H1) only `G` has that hostname, (H2) every other config proposes GROUP14 only,
  (H3/H4) `G`'s peers all have local address A and no destination A (so `G` never answers itself).
- H1 via `native_decide` on hostname uniqueness over 1..1000 (N1, N2); H3/H4 via `native_decide` on
  `G`'s 999 peer configs; H2 structurally.
- Main theorem: take the network `i3-2` (site 3, level 2) and apply `topo`.
- `date`: Thu Dec 31 04:04 UTC 2026 — `./check.sh` reports "Your solution is okay!".
