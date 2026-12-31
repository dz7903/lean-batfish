# Notes

Started: Thu Dec 31 04:02:18 UTC 2026

## Answer
The network does NOT have the property: `Company.no_same_level_tunnels` is proved in
`solution/Solution.lean`, for all `sites ≥ 3`, `levels ≥ 2`. No `native_decide`, no extra axioms.

## Why
`innerGroup 3 2 = "GROUP5"`; every other gateway (inner and outer) uses `"GROUP14"` in its only IKE
proposal `"10"`. `ikeCompatible` requires equal Diffie–Hellman groups, so any session that `i3-2`
initiates has `ikeProposal = none` unless the responder's config is `i3-2` itself, and so it is
not established. `TunnelSetup` needs `i3-2` to initiate an encrypting session toward `b.gateway`,
which is `i{s}-{l}` with `s ≠ 3`, so it is a different hostname.

## Proof structure
- `innerName_inj`, `outerName_ne`: names are injective (via `Nat.toDigits`, `'-'` not a digit,
  `Nat.ofDigitChars_ten_toDigits`).
- `proposals_of_mem`: each config has proposals `#[("10", ike (groupOf hostname))]`.
- `edge_of_mem`: each topology edge comes from `session ic rc i r` with matching hostnames.
- `ike_of_protects`, `compat_of_matching`, `group_eq_of_compat`: a protecting session forces equal
  groups.
- Main theorem: take `a = i3-2`, then the groups differ, which is a contradiction.

Done: Thu Dec 31 04:05:07 UTC 2026. `./check.sh` reports "Your solution is okay!".
