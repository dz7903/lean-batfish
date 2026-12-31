# Notes

date: Thu Dec 31 03:55:33 UTC 2026  — started 03:55 UTC, finished

**Answer:** the network does NOT have the property; `Company.no_same_level_tunnels` is proved.

**Approach.** In `spec/Model.lean`, `innerGroup 3 2 = "GROUP5"` while every other gateway's IKE
proposal uses `GROUP14`. With 3 sites and 2 levels, `i3-2`'s IKE proposal is compatible with
no peer's (`ikeCompatible` compares the DH group), so no session it initiates is established,
so `TunnelSetup` from `i3-2` fails.

**Proof.** `i32_unprotected` (native_decide): every edge in `topology (configs 3 2)` whose initiator
host is `i3-2` has `session.protects = false`. The main theorem instantiates the hypothesis at
sites = 3, levels = 2, network `i3-2`, and contradicts the edge `e` it yields.

**Status.** Complete; `./check.sh` reports "Your solution is okay!". Nothing remains.
