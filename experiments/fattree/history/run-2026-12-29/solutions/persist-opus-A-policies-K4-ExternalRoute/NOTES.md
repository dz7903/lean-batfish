# Notes: `Company.Policies.K4.external_route`

**Status: proved.** `./check.sh trial policies 4 ExternalRoute` accepts the solution (18:35). Details at the end.

## Timeline
- 16:24 start. Read the spec, `Router.update`, the policy interpreter and the configs.
- 16:55 Concrete simulation (in `/work/scratch`, outside the solution): for each of the 48
  combinations (d, t, s), a representative announcement propagated down from the gateways
  reaches every router. The theorem looks true.
- 17:05 `Abs.lean`: abstract evaluator for the policy fragment the route maps use. When the AS-path
  lists take their intended values, every router is reached in all 48 combinations. Leaving the
  lists unknown makes many routers unreachable, and 17 of the 18 list shapes are needed. So
  liveness needs facts about `Regex.find` on `render (N ++ W)` for arbitrary WAN paths `W`.
- 17:03 `Rx.lean`, `Dfa.lean` proved.
- 17:27 `Paths.lean`, `Sound.lean` proved.
- 17:47 `QSortMem.lean`, `RouteFacts.lean`, `Net.lean`, `Transfer.lean` proved.
- 17:52 `Safety.lean` proved.
- 17:53 `Live.lean` proved.
- 18:07 `TierOK` invariant (routes for `p` below the gateways carry `downTag`; network ASes on
  their paths are of higher tiers) added to `PInv`, with `transfer_tier`; all files compile
  without `sorry`.

## What is proved (all without `sorry`)
- `Rx.lean`: `ends_iff`: `Regex.ends` is sound and complete for a declarative matching relation
  `Mt` (iterations unbounded or at most once, with bodies that consume). The private helpers of
  `Regex.ends` are reached by an existential "handle" whose components unify with them.
- `Dfa.lean`: `find_eq_runQ`: on strings of digits and spaces, `Regex.find` is computed by an
  automaton over partial derivatives.
- `Paths.lean`: `check_sound`: one computed check yields a property of the automaton states after
  `render (N ++ 64500 :: asns)` (N from a list of network ASes, asns positive and below
  4200000000) and after `render (64500 :: asns)`. Small explorations run in about one second each;
  exploring all 25 regexes in one product is too slow, so it has to be split per list.
- `Sound.lean`: `process_sound`: the abstract evaluator `Abs.ai` is sound for `Policy.process`
  (results and output edits).
- `QSortMem.lean`: `mem_qsort`, proved through `import all Init.Data.Array.QSort.Basic`.
- `RouteFacts.lean`: export/import decomposition, effect of edits, membership in `unionComms`
  and `CommunitySet.ofArray`.
- `Net.lean` / `Transfer.lean`: `transfer_good` (a good route for `p`, exported over any link and
  imported, is good) and `wan_good` (an announcement in order, once imported at a gateway, is good).
  The checks `routers_safe` and `routers_wan` are decided by `native_decide`.
- `Safety.lean`: `pinv_update`: every update keeps the per-router invariant (AllFwd; every route
  for `p` in `bgp`, `bgpBest`, `main` is `Good`; main RIB built by `mainRib`). Together with
  `run_invariant_adm`, this gives the second half of the requirement at every time.
- `Live.lean`: `has_after` (an update with a fresh source selects a route for `p`),
  `resolve_eventually`, `has_eventually` (fairness: a router whose source eventually always offers
  `p` over an accepting link eventually always has a best route for `p`).

## What remains
1. (Done at 18:07: `TierOK`, `transfer_tier`, `linkDir` check; the invariant `PInv` now carries
   `TierOK (tierOf i)`, which rules out the AS-loop drop on downward links.)
2. **Regex facts for liveness:** per AS-path list, `check_sound` with the list's regexes and the
   class regexes they depend on (`P`: list value equals the value predicted from the class), and
   for each class regex its invariance under prepending network ASes. INTERNAL-AS only with N = [].
   Then a loop lemma for `AsPathAccessList.permits`.
3. **Prefix-list facts:** `RouteFilterList.permits p` for `p` of class `d`, by range inclusion or
   disjointness (`NetRange.subset` in the library, disjointness to prove with `bv_decide`).
4. **Plan check** per (d, t, s) (computed): an order of the routers with, for each, a gateway
   source or an accepting downward link from an earlier router. Then `LinkAccepts`/`WanAccepts`
   follow from `process_sound` with the exact environment.
5. **Assembly** in `Solution.lean`: `inv_run` (safety), `has_eventually` along the plan, and the
   maximum of the times over the branch routers.
- 18:19 `Accept.lean` (`link_accepts`, `wan_accepts`), `Plan.lean` (exact environments, reach
  plan, `plans_ok` by `native_decide` for all 48 combinations) and `Solution.lean` (assembly of
  `external_route`) compile. The only `sorry`s left are in `Solution.lean`: `class_inv` (class regexes
  ignore prepended network ASes), `env_ok` and `wan_env_ok` (the exact environments are true:
  AS-path lists via the regex explorations of `Paths.lean`, prefix lists via ranges).
- 18:27 `RegexFacts.lean` (`class_inv'`: the class regexes ignore prepended network ASes, by four
  explorations), `ListFacts.lean`/`ListCheck.lean` (`keys_ok`: every AS-path list shape of the
  network takes its intended value on `render (N ++ W)`, about 3 minutes of `native_decide`),
  `ListSound.lean`/`EnvProof.lean` (`env_ok'`, `wan_env_ok'`), `RflFacts.lean` (`rfl_sound`:
  prefix lists on prefixes of class `d`, by range inclusion or disjointness). `Solution.lean`
  has no `sorry` left.

## Final check (18:35)
`./check.sh trial policies 4 ExternalRoute`: audit ok; comparator: "Lean default kernel accepts
the solution. Your solution is okay!" (exit 0). The longest step is `ListCheck.lean` (`keys_ok`,
about 9 minutes of `native_decide`).

## Structure of the proof
- Safety (`Safety.lean`): per-router invariant `PInv` kept by every update (`pinv_update`).
  Routes for `p` are `Good` (network, BGP, path `N ++ W` with `W` in order and of class `t`,
  `externalTag`, service `s`, no NO_EXPORT/NO_ADVERTISE), and `TierOK` (`downTag` below the
  gateways; network ASes on the path of higher tiers).
- Liveness (`Live.lean`, `Accept.lean`, `Plan.lean`): `reachN` (computed) orders the routers from
  the gateways down. `plans_ok` checks that every branch router is reached, for all 48 (d, t, s).
  Fairness then gives a time after which each reached router always has a best route for `p`.
- Policies: the abstract evaluator `Abs.ai`, sound for `Policy.process` (`Sound.lean`).
- Regexes: `Regex.ends` is sound and complete for a declarative semantics (`Rx.lean`). A
  partial-derivative automaton (`Dfa.lean`) is explored over all renderings of paths
  `N ++ 64500 :: asns` (`Paths.lean`, `check_sound`).
- Prefix lists: range inclusion (library) and disjointness (`RflFacts.lean`).
- `QSortMem.lean` uses `import all Init.Data.Array.QSort.Basic` to reach the private helpers of
  `Array.qsort`.
