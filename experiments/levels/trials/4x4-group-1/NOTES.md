# Notes

date: Thu Dec 31 03:53:23 UTC 2026 — done.

**Answer:** the network does NOT have the property; proved `Company.no_same_level_tunnels`.

**Evidence / approach:** evaluating `topology snapshot.configs` (180 edges) shows that the inner
gateway `i3-2` (site 3, level 2) is never the initiator of an edge whose session `protects`
(every session from i3-2, and to it, fails to establish an encrypting proposal). `TunnelSetup "i3-2" b`
needs such an edge, so `SameLevelTunnels` fails at `⟨"i3-2", 3, 2⟩`.

**Proof:** lemma `i32_no_protected` (native_decide: every topology edge has
`!(initiator.host == "i3-2" && session.protects)`), then unfold `SameLevelTunnels`/`TunnelSetup`
for i3-2 and derive a contradiction. `./check.sh` passes.

**Remaining:** nothing.
