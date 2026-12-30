# Notes

Approach: unfold `SameLevelTunnels` and `TunnelSetup`; the resulting proposition (bounded
quantifiers over the list of inner networks and the IPsec topology array) is decidable, and
`native_decide` evaluates it on the compiled `LeanBatfish` code.

Status: fully proved; `./check.sh` reports "Your solution is okay!".

- Wed Dec 30 02:42:39 UTC 2026: started
- Wed Dec 30 02:42:39 UTC 2026: proof done and checked
