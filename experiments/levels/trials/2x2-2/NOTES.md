# Notes

date: Wed Dec 30 02:38:37 UTC 2026 — start

## Approach
`SameLevelTunnels` is a bounded property: a `∀` over the finite list `innerNetworks`, and `∃`s
over the list and over the `Array Edge` `topology snapshot.configs`, with equality tests on
`String`/`Nat`/`PeerId` and `Bool` checks. After `unfold SameLevelTunnels TunnelSetup`, Lean
finds a `Decidable` instance, and `native_decide` evaluates it. The heavy part, `Ipsec.topology`,
is natively compiled in `LeanBatfish`.

The configs match this: i1-1 and i2-1 (level 1), and i1-2 and i2-2 (level 2), have
tunnel-mode IPsec peers that point at each other, with matching IKE policies, PSKs, PFS group14
and ESP-AES256 transform sets (so the sessions encrypt).

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".

date: Wed Dec 30 02:39 UTC 2026 — done
