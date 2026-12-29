# Notes: Company.Policies.K4.external_route

date: Tue Dec 29 20:09:54 UTC 2026 — start
date: Tue Dec 29 20:36 UTC 2026 — simulated all 48 (d, t, s) combinations: no counterexample
date: Tue Dec 29 20:40 UTC 2026 — skeleton builds (Eventually.lean, glue in Solution.lean)
date: Tue Dec 29 20:44 UTC 2026 — Main.lean (updates succeed, next hops resolve) and Live.lean (liveness of one update) proved
date: Tue Dec 29 20:53 UTC 2026 — Safe.lean (safety of one update) proved; invariant made per router (GoodAt)
date: Tue Dec 29 20:55 UTC 2026 — stopped: 4 single-route `sorry`s remain (see below)

## Status

**The theorem is NOT proved.** `Solution.lean` states `Company.Policies.K4.external_route` with
the challenge's exact statement and derives it from four lemmas left as `sorry`, so
`./check.sh trial policies 4 ExternalRoute` rejects it. The audit flags the `sorry`s.

All four are statements about **one route** passing through `Bgp.exportRoute` and
`Bgp.importRoute`, that is, through the routers' route maps. Everything above that level is
proved: schedules, fairness, invariants, a router's update, BGP selection, the main RIB and
next-hop resolution.

I believe the theorem and the four lemmas are **true**. Evidence is at the end.

## Proof architecture

* **Invariant** (`Inv p t s i x`, per router, holds at all times, via `run_invariant_adm`):
  every route of `x` is usable for forwarding (`AllFwd`). Every route for `p` in `x.bgp`,
  `x.bgpBest` or `x.main` is `GoodAt t s i`, meaning:
  * `Good`: carries `65003:1`, is `OfClass t` and `OfService s`, is routing, has no
    `NO_EXPORT`/`NO_ADVERTISE`, is learned over eBGP (`protocol = bgp`, `isBgpRoute`);
  * its AS path is `pre ++ 64500 :: asns`, with `pre` among the ASes of routers in higher
    tiers than `i` (`upAses i`) and every AS in `asns` < 4200000000;
  * `i` is a gateway or the route carries `65000:1`.
* **Liveness**: `MainOk` (the session next hops resolve) holds after every update. A gateway
  that reads its own `MainOk` gets an active best route for `p` from its WAN input
  (`gateway_route`). Router `i` gets one when it reads one at `k` over an open session
  (`Feeds`, from `LinkOpen`). `eventually_of_deps` turns each of these into "eventually
  forever", and the chain branch ← dist ← hub ← gateway (`branch_chain`) carries it down to
  every branch. `bound_fin` gives a common time.
* The requirement's second half follows from the invariant (`bgpBest` routes for `p` are
  `Good`).

## Files (all build with `lake build experiments.fattree.runs.trial.Solution`)

* `Eventually.lean` (complete, generic): `bound_list`, `bound_fin`, `run_succ`,
  `eventually_of_deps` (under a fair schedule, if an update of `i` that reads `P`-states of
  `ks` yields `R`, and the `ks` are eventually always `P`, then `i` is eventually always `R`).
* `Main.lean` (complete): `stepCheck_ok`, `fwdCheck_ok`, `linkCheck_ok` (`native_decide`);
  `update_main`: every admissible update succeeds, keeps `AllFwd`, and gives `MainOk` (each
  session's remote address and each WAN peer's address is in the subnet of a connected base
  route, which survives in the main RIB).
* `Live.lean` (complete): definitions `Good`, `GoodAt`, `Inv`, `HasRoute`, `LinkOpen`,
  `WanOpen`, `upAses`. Shape facts by `native_decide` (`shape`): no OSPF, IS-IS, conditional
  statics or generated routes; no multipath; no add-path; base routes inside own blocks; index
  = position. Then:
  * `step_main`, `main_bgp`: the main RIB's routes for an external prefix are BGP best routes;
  * `hasRoute_of_best`: a routing best route for `p` makes an active one;
  * `best_of_link`, `best_of_wan`: a route received over an open session, or from the WAN,
    gives a best route for `p`.
* `Safe.lean` (complete): definitions `LinkGood`, `WanGood`. `origin` (`native_decide`): no
  configured announcements, no aggregates, no per-neighbor generated routes.
  `safe_of_transfers`: an update keeps every route for `p` `GoodAt`, given `LinkGood` on every
  session and `WanGood` on every router. Redistribution never takes BGP routes, and the main
  RIB's routes for `p` are BGP routes.
* `Solution.lean`: the theorem; the four `sorry`s; the glue (`inv_update`, `mainOk_update`,
  `feeds_of_link`, `gateway_route`, `live_of_feeds`, `external_route`) is proved.

## What remains (the four `sorry`s in Solution.lean)

1. `link_good i l`: export by the sender then import by `i` turns a `GoodAt sender` route for
   `p` into a `GoodAt i` route.
   * Up-links refuse it (it carries `65000:1`; every up-link denies `DOWN` at one end).
   * Down-links keep the communities and add only `65000:1` / `65020:*`. The eBGP export
     prepends the sender's AS (≥ 4200000000; `send-community` is on every internal session;
     `allowRemoteAsOut = always`). `preExport` clears `nonRouting`. The protocol stays `bgp`.
   * Needs: a frame analysis of the route maps (in the style of `Policy/Frames.lean`:
     communities grow only by non-service literals, AS path unchanged), and the **regex lemma**:
     `OfClass t` is preserved by prepending an AS ≥ 4200000000 to `pre ++ 64500 :: asns`
     (reasoning about `Regex.ends` for the four `classRegex`).
2. `wan_good g`: `FROM-WAN` on an in-order announcement adds `65003:1` when it accepts, and
   changes neither the path nor the service tags. Needs path-sensitive policy analysis (every
   accepting path runs `set community 65003:1 additive`). No regex lemma needed (the path is
   unchanged).
3. `wan_open g`: `FROM-WAN` accepts every in-order announcement of `p`:
   * `OWN` doesn't match (`External p`; the prefix list equals `ownBlocks`);
   * `INTERNAL-AS` = `(,|\{|\}|^|$| )42[0-9]{8}(,|…)` doesn't match ASes < 4200000000 (regex
     plus decimal rendering);
   * `INTERNAL` communities are absent (`InOrder`);
   * on gw1 and gw2, `KNOWN` *does* match every class-t path (a regex lemma in the "match"
     direction).
4. `branch_chain b`: a chain branch ← dist ← hub ← gateway of sessions that pass every
   `GoodAt` route for `p`. The chain depends on (d, t, s): e.g. `br0_2` has only `dist0_1` and
   `dist0_2`, and `FROM-DIST0_2` denies `CLASS-1` while `FROM-DIST0_1` denies `CLASS-3`. It
   needs, for a symbolic prefix of class d and a symbolic path of class t:
   * the routers' prefix lists vs `InDest` (variants like `8.0.0.0/8 + 9.0.0.0/8 ge 16 le 24`
     vs `8.0.0.0/7`);
   * their ~20 Java regexes vs `classRegex` (e.g. `(,|\{|\}|^|$| )7018 .`,
     `[^0-9](2914 6939|6939 2914)( |$)`, the CLASS-2 deny/permit lists, `PATHS-*`, `KNOWN`).

   A practical route: an abstract interpreter of `Policy.Eval` whose guards are resolved by
   oracles (prefix sets by class d, communities by the known marks, AS-path lists by class t),
   proved sound once and run by `native_decide` on every session and every (d, t, s); plus the
   regex lemmas proved once per distinct regex.

I estimate the remaining work at several days, mostly the abstract interpreter and the regex
lemmas. That is why I stopped.

## Why I believe the theorem is true

* **Simulation** (scratch files in `/tmp`, not part of the solution; `#eval` of
  `Network.iterateArray`, 7 synchronous steps). For every d ∈ 1..4, t ∈ 1..4, s ∈ 1..3, every
  gateway received an announcement of a representative prefix of class d (8.1.0.0/16,
  130.0.0.0/12, 201.2.3.0/24, 45.16.0.0/16), path of class t (`64500 174 999`,
  `64500 123456`, `64500 2914 6939 5`, `64500 7018 5`) and community `65010:s`. In all 48
  runs every branch router selected a route for the prefix, and every selected route carried
  `65003:1` and `65010:s`.
  * In 5 of these runs I also checked the structural parts of `GoodAt` on every route for `p`
    at every router (path prefix among `upAses`, `65000:1` below the gateways, protocol
    `bgp`). They all held.
* **Configs**:
  * every internal session has `send-community`;
  * the only `set` statements are `local-preference`, `metric 20` and additive communities
    `65000:1`, `65003:1`, `65020:*`: no service tags, no removals, no prepends;
  * every gateway's `TO-HUB*` adds `65000:1`;
  * the only community lists are `DOWN`, `SERVICE-*`, `INTERNAL`, `EXTERNAL`, so the WAN's
    other communities don't matter.
* **Regexes and prefix lists**: I checked each variant by hand against `classRegex` and
  `InDest` on what can occur. ASes are decimal without leading zeros; the WAN part of a path
  starts with 64500; the network's ASes are 10-digit numbers starting with 42.
* `Network.stepCheck` passes, so no update fails (otherwise a router would keep its state).
