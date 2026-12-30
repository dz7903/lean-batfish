# Notes

Started: Wed Dec 30 02:37:27 UTC 2026

## Approach
`SameLevelTunnels` over the two inner networks (i1-1 at site 1, i2-1 at site 2, both level 1) comes down to
`TunnelSetup` for i1-1→i2-1 and for i2-1→i1-1. I wrote `tunnelCheck`, a Boolean version of `TunnelSetup`
(nested `Array.any` over `topology`), proved it sound (`tunnelCheck_sound`), and checked both directions with
`native_decide`. The case split over `innerNetworks` is done by `simp`/`rcases`.

## Status
Fully proved; `./check.sh` passes ("Your solution is okay!").
Wed Dec 30 02:38:17 UTC 2026: done.
