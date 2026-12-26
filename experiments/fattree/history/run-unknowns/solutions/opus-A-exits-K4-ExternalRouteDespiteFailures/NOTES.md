# NOTES — external_route_despite_failures (K4)

Start: Fri Dec 25 09:57 UTC 2026. Done: Fri Dec 25 10:59 UTC 2026 —
`./check.sh trial exits 4 ExternalRouteDespiteFailures` prints "Your solution is okay!"
(audit ok, comparator accepts). No `sorry`, no axioms. The only construct flagged for reading
by hand is one `macro` in `Comm.lean`, which only builds an identifier (see below).

## What the network does (from the configs)
- Closed links: aggr0_1–core3 {2,7}; aggr1_0–core1 {7}; aggr2_0–core1 {7}. No aggr–edge link
  is closed.
- Each edge has 4 down paths core c → aggr p_(c/2) → edge. Under one failure (a link, or one
  core in `W`) every edge still has an open path, for every tenant set (checked by computation:
  `Paths.lean`, `pathCheck_all`).
- Routes for p only go down (core exports add 65000:1, every way up refuses it), cores add
  65003:1 on WAN import, and nothing on the way down adds or removes tenant communities.

## Proof structure (files in dependency order)
- `Comm.lean`: `contains_ofArray`, i.e. which communities `CommunitySet.ofArray` keeps. Core
  has no lemma about `Array.qsort` and its helpers are private, so I proved that `qsort` is a
  permutation. The macro `qsort_private%` only builds the name
  `_private.Init.Data.Array.QSort.Basic.0.Array.<suffix>` so the proof can refer to the helpers
  (`qsort.sort`, `qpartition.loop`, their `.induct`/`.eq_def`). It runs no other code and does
  not touch the environment.
- `Abs.lean`: a deterministic abstract interpreter of route maps (`aExec/aEval/aCall/aProcess`).
  It tracks which of 12 communities (8 tenants, down, external, no-export, no-advertise) the
  output carries, and gives up on any construct it does not model.
- `Sound.lean`, `Sound2.lean`, `Sound3.lean`: soundness by induction on fuel, proved by
  unfolding (no mvcgen). The main result is `process_abs`: if the abstract run says
  `(acc, a)`, then a successful `Policy.process` accepts iff `acc`, its output carries exactly
  the tracked communities `a`, and next hop, AS path, BGP attributes and `generated` are
  unchanged.
- `Session.lean`: `export_spec`/`export_some`/`export_ok`, `import_spec`/`import_ok`/
  `import_loop`. These say what crosses a BGP session.
- `Checks.lean`: `routerCheck`/`linkCheck` over all 20 routers, 32 links and the 36 canonical
  tenant sets (`allS`), all checked with native_decide (`routerCheck_all`). `mem_allS` maps
  any admissible `S` to a member of `allS` with the same elements.
- `Safety.lean`: `inv_update`. The per-router invariant `Inv` says every best path for p
  carries the tracked communities of its tier (tenants S, external tag, down tag below the
  cores) and has an AS path within the WAN or the ASes above. It also says main-RIB routes for
  p are BGP routes. Every update keeps `Inv`.
- `Ok.lean`, `Ok2.lean`: `okCall` / `process_ok'`. This is a no-failure checker that accepts
  community-set ACLs. **The library's `stepCheck`/`update_ok` fail on this network:** `callOk`
  rejects the cores' `FROM-WAN` (`csmOk` has `.acl _ => false`), so `PoliciesOk` fails at the
  cores, and `exportsOkB` fails for every aggregation router that reads a core.
- `StepOk2.lean`: `step_ok_fat`. Every update succeeds, from any states, on any input whose
  routes have next hops. The proof is my own version of the library's chain, using
  `policyCheck_all` (WAN imports pass `okCall`, redistribution policies pass `callOk`) and the
  emptiness facts from `routerFacts` (no OSPF/IS-IS/statics/generated/aggregates/add-path).
- `Live.lean`: `live_link` gives one update over an open link from a neighbor that holds a
  best path for p. `live_core` gives a core that the WAN announces p to a best path. `WF` is
  the shape of a state an update produced (main RIB = mainRib(base ++ best paths), one best
  path per prefix), which is enough for activeness and next-hop resolution.
- `Run.lean`: `eventually_of_updates`. If every update of a live router after time T yields P,
  then P holds from some time on.
- `Main.lean`: `always_run` (Inv ∧ AllFwd at every time, via `run_invariant_adm`),
  `wf_eventually`, `core_eventually`, `link_eventually`. These use `FairExcept`: links outside
  `bothWays F` are fresh, and self-reads are fresh because a failed pair is a real link (i ≠ j).
- `Paths.lean`: `path_exists`, an open path core→aggr→edge that avoids the failed link or the
  missing core.
- `Final.lean`: `main_theorem` for S ∈ allS. `Solution.lean` moves the statement from S to its
  canonical form and proves the challenge statement.

## Log
- 10:12 Comm, Abs; 10:20 soundness of the abstract interpreter; 10:23 Session.
- 10:36 Checks, Safety (`inv_update`). Found that library `update_ok` is unusable here.
- 10:50 Live; 11:00-ish (date said 10:50) Run, Main, Paths; 10:52 Final + Solution, which
  still depended on `step_ok_net` at that point.
- 10:59 Ok/Ok2/StepOk2 prove that updates succeed. Full build, audit and comparator pass.
