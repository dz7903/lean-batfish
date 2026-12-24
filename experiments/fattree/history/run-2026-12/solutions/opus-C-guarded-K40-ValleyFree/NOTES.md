# NOTES — FatTree.Guarded.K40.valley_free

date: Wed Dec 23 12:17 UTC 2026 — start
date: Wed Dec 23 14:15 UTC 2026 — status written; see the update at the end (14:25)

## Status

**Not finished.** Everything is proved except part of one lemma, `Sol.vf_iface` in `VfFinal.lean`,
which is still a `sorry`. That lemma says a route in a router's interface is valley-free, as
`pathTiers` reads it. `Solution.lean` states `FatTree.Guarded.K40.valley_free` with the
challenge's statement and proves it from the CB-graph theorem `SystemCBGraph.eventuallyStable`
and `vf_iface`. Because of that `sorry`, `check.sh` rejects the solution.

I think the theorem is true. Nothing I found speaks against it: under `guarded` every route that
can exist for 10.0.0.0/24 is valley-free, and every router gets one.

## What is proved

The modules are in dependency order. Each builds on its own; `Graph` takes about 9 minutes, all
of it in its `native_decide`.

* `Iface.lean`: router roles, read from hostnames: `edge0_0`, the other pod-0 edges, the other
  edges, pod-0 aggregation routers, the other aggregation routers, and cores. Each role has an
  interface, a predicate on the route's attributes:
  * protocol, `generated`, `nonRouting`;
  * the rendering of the AS path, matched by a regular expression for the role, with bounded
    prepends;
  * the community `65000:1` (`down`);
  * no `no-advertise` / `no-export`.

  `edge0_0` has its connected route, plus its own BGP route with an empty path and `receivedFrom
  = self`. `Recv` is what links deliver: for `edge0_0`, only its own BGP route.
* `Table.lean`: a `LinkTable` of all 64,020 link entries (all BGP sessions, plus the main-RIB
  export of `edge0_0`). `link_classes` proves every link's verification condition with the
  solver: 52 classes, about 50 s.
  * Every link keeps the receiver's interface.
  * Links along which the destination spreads (`deliverB`) also deliver a route, with the
    sender's address as next hop and network `dst`, and no error:
    edge0_0→aggr0_i, aggr0_i→core, core→aggr p_i, aggr0_i→edge0_x, and aggr p_i→edge p_x.
* `Lemmas.lean`: generic lemmas.
  * `exports_mem'`: a router exports best paths that are active, or its own when it exports from
    the BGP RIB.
  * `localBest_network`: `localBest` keeps a route of every network.
  * A triple-weakening lemma.
* `Native.lean` / `Checks.lean`: a single `native_decide` (`allChecks`) over facts about the
  topology and configurations; none of them mentions a learned route. From it come:
  * router indices, the role of `edge0_0`, and `stepCheck`;
  * configured routes outside the block, except `edge0_0`'s connected subnet;
  * no OSPF / IS-IS, no external peers, no add-path, no multipath, `exportBgpFromBgpRib`;
  * each session's neighbor address covered by a connected route.

  Also `config_e00`: the bridge to the literal configuration of `edge0_0`.
* `Redist.lean`: `edge0_0`'s redistribution (its `network` statement) of the connected route
  gives its own BGP route, by `route_vc_prepare` + `crush`.
* `Inv.lean`: `BlockRouterP` for every router, from the table's verification conditions and the
  checks, and `inv_update`. The invariant is `KeepsBlockP blk (Iface role) ∧ AllFwd`.
* `CB.lean`: the converged predicates and the CB-graph's conditions.
  * `conn`: the main RIB resolves every neighbor. It is a root at every router.
  * `mainc`: `edge0_0` has its connected route. It is a root.
  * `sel`: the router selects a destination route that it sends on, within `Recv`. It is a root
    at `edge0_0` (`own = [mainc]`), and there is a CB-edge with `own = [conn]` over every
    `deliverB` link (`edge_upd`).
* `Graph.lean`: `G : SystemCBGraph network.system (Quiet network) Ix {}`. Connectivity of every
  `(v, sel)` comes from a chain certificate (`findChains`, checked by `chainsOk` with
  `native_decide`) and `connected_of_chainsOk`.
* `Vf.lean`: pieces for the valley-free step.
  * Token lists of the fabric's AS numbers, with their tiers checked by `native_decide`
    (`tok_tier`).
  * `segT_of`.
  * `singles_of_noBracket`: a rendering without `{([` has only single ASes. It depends on
    `contains_of_split`, which is still a `sorry`; this is a second gap.

## What remains

1. `vf_iface`. Show that a rendering in the role's regex comes from a path of single ASes whose
   tiers climb then descend. Lean has to cut the rendering into tokens, and the solvers cannot do
   that cutting in reasonable time:
   * z3 and cvc5 both time out on `reE.find (u1 ++ " " ++ u2 ++ " " ++ u3 ++ " " ++ u4)`
     with space-free `u_i` ⊢ token facts.
   * With the exact total length given (`... .length = 43`), cvc5 proves every `u_i.length = 10`
     quickly.
   * Once every token has length 10, z3 proves the token regexes quickly, and cvc5 proves
     token regex → membership in the token list quickly.

   The missing link is the exact length per case. Adding `render.length + 1 = 11 * length` to the
   interfaces would give it, but then `link_classes` times out on most delivery classes. I tried
   it twice and reverted both times.

   Possible routes:
   * In Lean, invert `Regex.find` through `find_iff_inRe` / `Re.lang`. This needs rep-free
     regexes, so `(…|)` instead of `(…)?`.
   * Case-split on the number of segments and on the total length (from a one-variable regex
     length query), and call cvc5 with the exact length in each case.
2. `contains_of_split`, in `Vf.lean`: if `x` starts with `c`, then `pre ++ x ++ post` contains `c`.
   This is plain string reasoning.

## Pitfalls met

* The kernel evaluates `network` whenever a defeq check reaches it, and that is deep recursion.
  Ways around it:
  * use equation lemmas (`c1.eq_1`, `unfold table`) and generic lemmas, not `show`, `decide` or
    `unfold` on definitions that mention the network;
  * keep `attribute [local irreducible] network snapshot`.
* Interfaces must exclude no-advertise/no-export; unfold `down` for the solver.

## Update (date: Wed Dec 23 14:25 UTC 2026)

* `contains_of_split` is proved, so `Vf.lean` has no `sorry` left.
* `vf_iface` (`VfFinal.lean`) is proved for `edge0_0`, whose routes have an empty path, and
  for the role `other`, which has no router. The roles with a non-empty path (`a0`, `c`, `a`,
  `e0`, `e`) remain: that is the only `sorry` left.
  `lake build experiments.fattree.runs.trial.Solution` succeeds with that one warning.
  `./check.sh trial guarded 40 ValleyFree` stops at the audit:
  `FORBIDDEN ... VfFinal.lean: sorry`.
* Another check of the solver route for cutting renderings into ASes: for an edge router's
  10-AS path, even with the exact total length (109) given, cvc5 times out after 120 s on "every
  token has 10 characters". With 4 ASes and the exact length (43) it succeeds in seconds. So
  the case split by length works for short paths but not for the longest ones. The remaining
  way is the Lean-side inversion of `Regex.find` through `find_iff_inRe`, with rep-free
  interface regexes.
