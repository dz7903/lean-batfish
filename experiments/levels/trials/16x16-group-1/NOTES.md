# Notes

Start: Thu Dec 31 03:52:58 UTC 2026

## Answer
The network does **not** have the property: `Company.no_same_level_tunnels` holds and is proved
in `Solution.lean`.

## Approach
I evaluated the IPsec topology (61200 edges) and checked every inner gateway. Only `i3-2` fails:
no edge it initiates (and in fact no edge touching it) has a session that encrypts. Its
`crypto isakmp policy 10` uses `group 5`, while every other gateway uses `group 14`, so IKE phase 1
never finds a compatible proposal.

## Proof
- `i3_2_no_protected_session` (`native_decide`): every edge of `topology snapshot.configs` either
  has an initiator other than `i3-2` or a session that does not protect.
- `no_same_level_tunnels`: apply the property to `⟨"i3-2", 3, 2⟩` (membership by `decide`). The
  `TunnelSetup` it gives contains an edge from `i3-2` whose session protects, which the lemma rules out.

Status: done. `./check.sh` reports "Your solution is okay!" — Thu Dec 31 03:54:36 UTC 2026
