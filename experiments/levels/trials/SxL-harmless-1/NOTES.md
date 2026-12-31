# Notes

date: Thu Dec 31 03:57:58 UTC 2026 — start

## Answer
`Company.same_level_tunnels` holds (proved in `solution/Solution.lean`, with helper lemmas in `solution/Names.lean`).

The only fault in the model is the stale key `level2-1-3-old` that `i3-2` uses for site 1, so the
tunnel i1-2 <-> i3-2 fails. The property needs only *one* same-level partner at another site, and
every gateway still has one: site 2 pairs with site 1, every other site pairs with site 2. (sites >= 3
makes site 2 exist and differ from 1.) Overlapping addresses (levels >= 64, or UInt32 wraparound)
only add edges to the topology, and `TunnelSetup` only asks that some edge exist, so they do no harm.
An interpreter check (sites 3..6 x levels 0..3, plus (3,70) and (4,66)) agreed before the proof.

## Proof
- `innerName_inj`: `Nat.toDigits 10` is injective (from `Nat.ofDigitChars_ten_toDigits`), so
  hostnames `i{s}-{l}` and `TO-i{s}-{l}` are injective in `s`.
- `nameMap_find`: looking up a key in a NameMap built from a list with injective keys returns that entry.
- `session_protects`: works out `session` symbolically between i{s}-l and i{t}-l, given that the keys agree.
- `edge_mem`: the edge belongs to `topology` (flatMap/filter membership; hosts differ).
- `tunnelSetup`, then the main theorem with partner t = if s = 2 then 1 else 2.

No native_decide is used. `./check.sh` passes: "Your solution is okay!"

date: Thu Dec 31 04:01:19 UTC 2026 — done, check.sh passes
