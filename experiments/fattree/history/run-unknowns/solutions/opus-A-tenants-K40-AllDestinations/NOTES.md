# NOTES — FatTree.Tenants.K40.all_destinations

- Started: Fri Dec 25 13:19:11 UTC 2026 (budget 3 h, until ~16:19).

## Status at the end of the budget (read this first)

**`Solution.lean` states the theorem and contains a complete proof, but I did not manage to
build it within the budget.** The proof reduces the theorem to 800 decidable facts (one
certificate check per destination) and evaluates them with `native_decide` in 40 modules
`K40P<p>.lean` (one per pod, 20 destinations each). The build was started at 14:38. By 16:00,
16 modules had run in parallel for 81 minutes (about 31 minutes of CPU each, since the machine
gives each of the 16 processes only ~40 % of a core); the first, `K40P2`, then finished
successfully (82 min); none failed. The full build needs ~4–5 hours of wall time on
this machine. So the K40 theorem is **not verified by a finished build**. Everything else below
is verified.

What is proved and built (only `propext`, `Quot.sound`, `Classical.choice` and
native_decide axioms):

* `Trial.sound` (`Sound.lean`): for ANY network `N`, the global checks `globalB N` and a
  per-destination certificate `certB N d U par rank o` imply
  `N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N d)`.
* `Trial.of_destCheck` (`Gen.lean`): the same from `destCheck N (outLinks N) d = true`, where
  `destCheck` computes the certificate (block invariant, tree of links) and checks it with
  `certB`.
* `Trial.K4.all_destinations` (`K4.lean`) and `Trial.K20.all_destinations` (`K20.lean`,
  `K20Pod*.lean`): the statements of the 4- and 20-pod challenges, fully proved (sanity checks
  of the method; the 20-pod build takes ~3 minutes).
* `Trial.K40.global` (`K40Global.lean`, ~3.5 min): the global checks hold at 40 pods.
* `Trial.K40.reach00` (`K40One.lean`, built in 62 s alone): the 40-pod requirement for the
  destination of `edge0_0`.
* `Trial.K40.all_destinations_of_checks` (`Reduction.lean`): the 40-pod statement from the 800
  facts `destCheck K40.network (outLinks K40.network) (serverSubnet p x) = true`.

What remains: let `lake build experiments.fattree.runs.trial.Solution` finish (the `K40P<p>`
modules). Making it faster would need a cheaper certificate (see "Cost" below).

I believe the theorem is TRUE: (1) a breadth-first propagation with the real export/import
semantics (scratch script, all 800 destinations) reaches every edge router; (2) the certificate
check passes for the one 40-pod destination evaluated and for all destinations at 4 and 20 pods.

## The method

Per destination `d` (origin `o` = the edge router announcing `d`):

1. **Safety, a block invariant** (library `Blocks.lean`): `U i` is the finite list of routes for
   `d` router `i` may ever hold, computed by propagation (`computeU`), including the
   over-approximations the check makes (main-RIB exports of non-BGP routes, redistribution).
   `blockRouterCheck` on every router makes `KeepsBlock (· == d) (U i)` an invariant of every run
   (`System.run_invariant_adm` + `step_block`).
2. **Liveness, a tree of links** from `o` (`computeTree`, breadth first): `par i` is the link over
   which router `i` gets `d`, `rank` decreases towards `o`. `edgeB` checks, for a tree link
   `k → i`, that EVERY route of `U k` that `k` may select (`isG`: network `d`, not a connected
   route) is exported by `k` and imported by `i` with the neighbor address as next hop; and that
   whatever `k` selects it exports (`keepModeB`: either all are its own routes, exported thanks to
   `exportBgpFromBgpRib`, or `k` has no base route for `d` and they are routing routes, so the
   selected one is the active main-RIB route). `certB` also checks that every edge router is in
   the tree, and the origin conditions (`originB`).
3. **Fairness** (`Fair.lean`): if what router `i` reads of routers `K` satisfies properties that
   hold eventually forever, and every update made from such reads gives `Q`, then `Q` holds of
   `i` eventually forever (`eventually_of_reads`). Then, by induction on `rank` (`Sound.lean`):
   * every router: after an update, next hops of BGP neighbors resolve (`conn_after`: the
     connected route has distance 0, BGP candidates distance ≥ 1 by `bgpCandidates_admin`);
   * origin: its main RIB has the connected route for `d` (`mainD_after`), then it originates a
     candidate and selects a route for `d` (`cands_of_originated`, `best_at_origin`);
   * tree node: the parent's selected route arrives as a candidate (`exports_mem'`,
     `bgpCandidates_mem`, `best_from_parent`), so a best path for `d` is selected
     (`selectBgp_nonempty`), and it is exportable (`good_after`; candidates are never connected
     routes, `cands_not_connected`, via `process_protocol`).

`globalB` checks per router: no OSPF/IS-IS/static/generated routes, no announcements,
aggregates, multipath or external peers, policies keep the distance, a connected route for each
neighbor address, no add-path, and that updates never fail. For the last one the library's
`Network.stepCheck` is FALSE on these fat trees: routers of the "single community list" style use
multi-line community lists, which Batfish models as community ACLs (`.acl`), and the library's
`callOk` rejects them (the evaluator never fails on them). `NoFailX.lean`/`StepOkX.lean` are
copies of the library's `NoFailure.lean`/`StepOk.lean` (namespaces `LeanBatfish.Policy.Ext[.S]`)
whose checks accept `.acl`, with the two extra proof cases. (The copy keeps the library's
`partial def defaultNamesIn`, a computable helper; the audit passes.)

Evidence collected before the proof: a one-route-per-router propagation with the real
export/import semantics (scratch script) reaches every edge router for all 800 destinations.

## Files

`Fair.lean` (fairness), `Steps.lean`, `Update.lean` (one update), `Cert.lean` (checks and
per-update lemmas), `Sound.lean` (soundness), `Gen.lean` (computing certificates),
`NoFailX.lean`, `StepOkX.lean` (updates never fail, with ACLs), `K4.lean`, `K20*.lean`,
`K40Global.lean`, `K40One.lean`, `Reduction.lean`, `K40P<p>.lean`, `Solution.lean`.

## Cost

Per destination the check evaluates `exportRoute`+`importRoute` (~10 µs each natively) for every
(route of `U sender`, session) pair, twice (computing `U`, then `blockRouterCheck`). At 40 pods
the edge routers hold one route per (aggregation router, core) path, and the origin's connected
route exported from the main RIB (an over-approximation `blockRouterCheck` makes) doubles them:
a few million pairs per destination, ~40–70 s each, 800 destinations. A symbolic argument (routes
tagged `65000:1` are never sent up by edge routers) would remove most of the pairs, but needs
reasoning about the policy interpreter on symbolic routes that the library does not provide.

## Milestones

- 13:19 start. 13:40 exploration (cost measurements in scratch, reachability evidence).
- 13:45 `Sound.lean` proved. 13:48 `NoFailX`/`StepOkX`. 13:49 `K4.lean` proved.
- 14:14 `K20.lean` proved (all 200 destinations, ~3 min of build).
- 14:36 a first attempt (80 modules of 10 destinations) killed after 20 min with none done;
  14:38 `K40One.lean` built in 62 s alone (one destination), so I relaunched the full run.
- 14:38 full build of `Solution.lean` launched (40 modules).
- 15:40 none of the first 16 `K40P` modules finished after 61 min (23 min CPU each); no errors.

- 16:00 still none of the first 16 `K40P` modules finished after 81 min (~31 min CPU each, i.e.
  more than 90 s of CPU per destination under this contention); no errors. The build is left
  running in the background; at this rate the 40 modules need several more hours.
- 16:00 `K40P2` (the 20 destinations of pod 2) built successfully after 82 min (4903 s) of wall
  time: its certificates all pass. At 16:10 it was still the only finished module; waves 2
  and 3 (24 modules) would need about 2.5 more hours on this machine.
- 16:10 end of budget. Built and verified: everything except `K40P<p>` (p ≠ 2) and
  `Solution.lean`. To finish: `lake build experiments.fattree.runs.trial.Solution`, then
  `./check.sh trial tenants 40 AllDestinations`.
