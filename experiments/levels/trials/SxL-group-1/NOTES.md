# Notes

Started: Thu Dec 31 03:54:49 UTC 2026

**Answer: the property does not hold.** `Company.no_same_level_tunnels` is proved in
`solution/Solution.lean` (no sorry, no native_decide). `./check.sh` passes.

## Why
`innerGroup 3 2 = "GROUP5"`; every other gateway's only IKE proposal ("10") uses GROUP14.
A tunnel needs a protecting session with `i3-2` as initiator, and that session's IKE
negotiation (`matchingIkeProposal`) finds no compatible proposal. So `i3-2` (site 3, level 2,
present since sites ≥ 3 and levels ≥ 2) has no tunnel set up.

## Proof structure
- `session_none`: a session protects nothing if both sides' IKE policies list only "10" and
  `matchingIkeProposal ic rc #["10"] #["10"] = none`.
- `gw_policy`, `gw_match`, `gw_session`: these hold for `gateway` configs whose DH groups differ.
- `mem_topology`, `mem_peers`, `mem_configs`: what membership in the topology, peers and configs tells us.
- `innerName_eq`: `innerName s l = "i3-2"` → s = 3 ∧ l = 2 (through `Nat.toDigits`);
  `outerName_ne`: outer names start with 'o', not 'i'.
- Main theorem: the initiator config is `innerGateway sites 3 2` (GROUP5), and the responder is an inner
  gateway at a site other than 3, so it uses GROUP14 → protects = false.

Finished: Thu Dec 31 03:57:52 UTC 2026
