# NOTES — Company.Regions.K4.external_route

date: Tue Dec 29 11:19:45 UTC 2026 — start

## Status (Tue Dec 29 11:51 UTC 2026)

**Not fully proved.** `Solution.lean` states the theorem with the exact statement and proves it
from the lemmas below. Everything compiles, and the only `sorry` in the dependency cone is the
single, clearly delimited theorem `Trial.K4.crossing` (`Crossing.lean`): facts about *one*
route crossing *one* BGP session (export policy, then import policy) or entering from the WAN.
`#print axioms Company.Regions.K4.external_route` = `propext, sorryAx, Classical.choice,
Quot.sound` + the `native_decide` axioms. `./check.sh trial regions 4 ExternalRoute` therefore
fails at the audit (the `sorry` in `Crossing.lean`) — and only there.

I believe the theorem is **true**: no counterexample in extensive simulation (below), and every
part of the argument except `crossing` is machine-checked.

## The proof, by module (all sorry-free except `Crossing.lean`)

| Module | Content |
| --- | --- |
| `Dynamics.lean` | Generic, for any `System`: `evAlways_of_reads` (under a fair schedule, if what router `i` reads eventually always satisfies `R`, an invariant holds, and an update from such states gives `Q`, then `i` eventually always satisfies `Q`); `evAlways_rank` (the same for all routers, by induction on a rank); `bound_fin`. |
| `Reduction.lean` | `Facts N p t` (per-router invariant `Inv`, a property `Q₀` every update establishes, a ranked liveness property `Q`) and `of_facts : Facts N p t → EventuallyStable (Announced N p t) N.init (Requirement N p t)`. |
| `Live.lean` | `q0_step` (after any update, next hops on all the router's links resolve, via `update_ok`, `step_fwd`, `step_parts`, `mainRib_nonempty`, `resolvable_mainRib`); `exports_mem'` (with `advertiseInactive`, a router sends the export of every best path); `selects_of_link`, `selects_of_external` (an imported route with resolvable next hop ⇒ the router selects a route for its prefix). |
| `Instance.lean` | `NetChecks` (computed facts), `PolicyFacts`, `q_step` (the liveness step: gateways from the WAN input, others from one chosen link from a lower rank), `factsOf`, `of_policyFacts`. |
| `Safety.lean` | `SafeChecks` (no OSPF/IS-IS/statics/generated/aggregates/announcements; base routes in own blocks), `exports_source`, `inv_step`: the invariant "every route for p in the main RIB and BGP RIB is `Good` at its router" is kept by every update (via `bgpCandidates_from`, `exports_inBlock`, `mem_selectBgp`, `mem_mainRib`, …). |
| `RouteFacts.lean` | `RouteFacts N p t` (Good/Reach/rank and six single-route facts) and `of_routeFacts`. |
| `K4Checks.lean` | `Trial.K4.checks : NetChecks N`, `Trial.K4.safeChecks : SafeChecks N` (native_decide). |
| `K4Defs.lean` | `goodB t i r` (BGP route; has 65003:1; of class t only (`classB`); no NO_EXPORT/NO_ADVERTISE; has 65000:1 unless at a gateway; AS path = ASes of routers of strictly higher tiers, then `64500`, then ASes in (0, 4200000000)); `rankOf` (gw 0, hub 1, dist 2, br 3). |
| `K4Facts.lean` | `choiceTable` (for each class and router, a link from the tier above open to the class, found by simulation), `choiceOk` (native_decide), `classB_ofClass`, `Crossing p t`, `routeFacts : Crossing p t → RouteFacts N p t`. |
| `Crossing.lean` | **OPEN**: `crossing : Crossing p t`. |
| `Solution.lean` | `external_route := of_routeFacts checks safeChecks hp (routeFacts h1 h8 (crossing …))`. |

## What remains: `Trial.K4.crossing` (4 statements about single routes)

With `Good i r := goodB t i r = true`:
1. `wan_live`: a gateway's import policy from the WAN accepts every announcement of p in order
   (`InOrder t`), keeping the WAN peer as next hop.
2. `wan_safe`: what it accepts is `Good` there.
3. `link_live`: over the chosen link (`choice t i`) into each non-gateway router, every `Good`
   route for p of the sender is exported and imported, with the sender's address as next hop.
4. `link_safe`: over every link, a `Good` route for p that is exported and imported is `Good` at
   the receiver (up-links reject, since routes there carry 65000:1).

Why it is not done: these quantify over symbolic routes (any AS path of class t, any extra
communities, MED, origin), so they need (a) symbolic evaluation of ~400 policy instances
(route maps wrapped in Batfish's generated `~BGP_PEER_EXPORT_POLICY~` policies: `If`,
`Conjunction`, `CallExpr`, `Not`, `MatchProtocol`, `LegacyMatchAsPath`, `MatchCommunities`,
`MatchPrefixSet`, `SetCommunities`, `SetLocalPreference`, `SetMetric`, `SetWeight`, `SetOrigin`),
which the network term only exposes through `native_decide` (it is built by `Network.build`);
and (b) facts about ~25 distinct Java regexes of the configurations vs `classRegex` on AS-path
renderings, e.g. that `(,|\{|\}|^|$| )[1-9][0-9]*[0-9][0-9][0-9][0-9][0-9]$` matches a path of
the shape above iff `classRegex 3` does, and that prepending an internal AS (10 digits, `42…`)
does not change any `classRegex u`. The library has nothing about the regex engine
(`LeanBatfish/Data/Regex.lean`, a position-set matcher) or symbolic policy evaluation beyond
networks/frames, and I judged both out of reach in the budget.
Suggested route: (a) an abstract evaluator for the policy fragment above, with a soundness
proof against `Policy.callPolicy` (guards as oracle values), checked per link by
native_decide; (b) a declarative semantics of `Regex.ends` and language lemmas for the needed
regexes on the token language `42xxxxxxxx* 64500 (n<4200000000)*`.

## Evidence that `crossing` (and the theorem) hold

- `tests/Scratch.lean.txt`, `tests/Scratch2.lean.txt`: synchronous simulation (`Network.converge`)
  for paths of every class: every router (all 40, so `Reach = True`) selects a route for p; every
  route for p in every RIB satisfies `goodB`; every crossing over every link yields `goodB` routes.
- `tests/Fuzz.lean.txt`: ~300 random paths (boundary ASNs 64511/64512/64767/64768,
  99999/100000, 17018/70180, 1740, 4199999999, repeated 64500, …) with extra communities:
  requirement holds at convergence.
- `tests/Scratch3.lean.txt`: direct test of the four `Crossing` statements on 2172 random
  single-class WAN paths with random extra communities (standard, opaque extended, large,
  non-transitive extended), at every router and link: no failure.
- Opaque extended communities and MED ≥ 2^31 in announcements: no failure (no policy matches
  on MED or on extended communities).
(The tests are kept as `.txt` because they use `#eval`, which the audit forbids in `.lean` files;
to run one, copy it to `X.lean` in this folder and `lake build experiments.fattree.runs.trial.X`.)

## Log

- 11:20–11:31 exploration; `Network.stepCheck = true`; no add-path, no announcements.
- 11:31 Dynamics.lean; 11:37 Reduction.lean, Live.lean.
- 11:42 Instance.lean, Safety.lean, RouteFacts.lean, K4Checks.lean.
- 11:46 K4Defs.lean, K4Facts.lean, Crossing.lean (sorry), Solution.lean; check fails only on
  that sorry.
- 11:49 random testing of `Crossing` (2172 paths): no failure.
- 11:51 tried the per-instance route for `crossing` (policy literal + `simp` on a symbolic
  route): blocked at the first step, since `RoutingPolicy`/`Statement` have no `DecidableEq`, so
  `native_decide` cannot prove `config.routingPolicies.find? n = some <literal>` (and the
  network term is opaque to the kernel). The way forward is a Bool-valued abstract evaluator
  of the policy fragment with a soundness proof in the style of
  `LeanBatfishLib/Lemmas/Policy/Accept.lean` (`acc_sound`, mvcgen), plus `process_ok` for
  termination; the regex facts would still remain. Stopped proof work here.

date: Tue Dec 29 11:51:56 UTC 2026 — final state: everything compiles; `./check.sh` fails only
on the `sorry` in `Crossing.lean`.
