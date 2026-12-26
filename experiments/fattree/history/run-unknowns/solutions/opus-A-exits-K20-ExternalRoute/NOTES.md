# NOTES — FatTree.Exits.K20.external_route

start: Fri Dec 25 15:43 UTC 2026
done:  Fri Dec 25 16:33 UTC 2026 — `./check.sh trial exits 20 ExternalRoute`: audit ok,
"Your solution is okay!" (no sorry; axioms: propext, Quot.sound, Classical.choice + native_decide).

## Status
**Proved.** `Solution.lean` states the challenge theorem and proves it as
`FatTree.Proof.external_route_of net_ok step_check …`.

## Approach
1. **Abstract evaluation of route maps** (`PolicyAbs`, `PolicySound`, `PolicyMain`).
   An abstract interpreter mirrors `Policy.exec/eval/callPolicy` (same fuel). It knows of the
   original route only whether some communities are present (three-valued `AEnv`) and whether
   some prefix lists permit it. Of the output it tracks the last `input ∪ literal`
   communities. `process_abs`: if the abstract interpreter evaluates a policy, then `process`
   succeeds with one of its abstract outcomes, and the output keeps next hop, AS path,
   network, protocol, … and has the predicted communities.
   `QSort` (a `module` with `import all`) proves `Array.qsort` permutes its input, which
   `Comms` uses for membership in `CommunitySet.ofArray` / unions.
2. **Good routes** (`Transfer`): a route for the prefix is *good* at tier τ for tenants S if it
   carries `externalTag`, exactly the tenants S, `downTag` iff τ ≠ core, no
   NO_EXPORT/NO_ADVERTISE, is a non-generated BGP route, nonRouting = false, and its AS path
   only has WAN ASes (< 4200000000), plus core ASes (aggr/edge) and aggr ASes (edge).
   `link_good`/`wan_good`: good routes stay good across a link/WAN session (from the boolean
   `linkCheck`/`wanCheck`); `link_accept`/`wan_accept`: over an open link every good route
   gets through. `fabric_permits_false`: the FABRIC prefix list never permits an external
   prefix.
3. **Checks** (`Checks`, `NetChecks`, `Facts`): `netCheck` = per-router structural facts
   (no OSPF/IS-IS/statics/aggregates/announcements, no multipath, base routes inside fabric
   blocks, eBGP + send-community + allowas `.always`, …), the invariant link/WAN checks for
   all 36 tenant sets of size 1–2, and for each edge and tenant set an open
   core→aggr→edge chain. `net_ok` by `native_decide` (~20 s).
4. **Invariant** (`Invariant.step_inv`): every route for the prefix in any router's
   bgp/bgpBest/main is good; uses the library's `bgpCandidates_from`, `exports_inBlock`,
   `step_parts`, selection lemmas. Holds at all times by `run_invariant_adm`.
5. **Liveness** (`Liveness`): every update succeeds (`update_okV2`), connected routes resolve
   link next hops after a router's first update, a core always has an active best route for
   the prefix from the WAN, and it propagates over the chosen open links (`hop_live`), using
   fairness (routers update infinitely often, reads become fresh). `Main.external_route_of`
   assembles it (tenant set normalised to one of the 36 masks).

## Notable finding
The library's `Network.stepCheck` is **false** for this network: `csmOk` rejects `.acl`
community-set matches, which Batfish produces for multi-line `ip community-list`s.
`NoFailure2.lean`/`StepOk2.lean` are copies of the library files with every declared name
suffixed `V2` (and the tactic macro renamed `goodV2`), importing the originals so that
auto-generated auxiliary lemmas are shared; `csmOkV2` accepts `.acl` lists whose lines are ok,
with the corresponding proof case added. `stepCheckV2` holds by `native_decide`.

## Files
QSort, Comms, PolicyAbs, PolicySound, PolicyMain, Checks, Transfer, NetChecks, NoFailure2,
StepOk2, Invariant, Liveness, Main, Facts (native_decide), Solution.
