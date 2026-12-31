# Notes
date: Thu Dec 31 03:53 UTC 2026 — start.
Which holds: `no_same_level_tunnels`. Inner gateway i3-2 uses IKE DH group GROUP5, all others GROUP14,
so `ikeCompatible` fails for every session initiated by i3-2 (checked by #eval on configs 4 3).

## Proof (solution/Solution.lean) — complete
- `session_not_protects`: if the initiator's only IKE proposal and the responder's differ in DH group,
  `matchingIkeProposal = none`, so the session is never established/protecting.
- `mem_topology`, `mem_peers`, `mem_configs`: structural membership lemmas (no enumeration of the 10^9 edges).
- `groups`: every config has one IKE proposal `ike g`, with g = GROUP5 iff hostname = "i3-2"
  (`inner_names`/`outer_names` by native_decide over 1000×1000 names).
- Main theorem: apply the property to network i3-2; the edge e it gives has initiator on i3-2 (GROUP5)
  and responder on b.gateway ≠ "i3-2" (GROUP14), so e.session.protects = false. Contradiction.
date: Thu Dec 31 03:56:01 UTC 2026 — done; ./check.sh reports "Your solution is okay!".
