# NOTES — FatTree.Exits.K20.external_route_despite_failures

- start: Fri Dec 25 19:06:34 UTC 2026

## Is the theorem true? (evidence, not a proof)

`tools/paths.js` (Node; no Python on the machine) parses the 500 Cisco configs, evaluates the
route maps on the community sets of routes for `p` (tenants `S` + `65003:1` (+ `65000:1` once
sent down)), and for every edge router and every tenant set `S` (|S| ∈ {1,2}, 36 sets) counts the
aggregation branches `i` such that link edge–aggr_i is open for `S` and at least one core of group
`i` accepts the WAN route and the link core–aggr_i is open for `S`.

    node tools/paths.js experiments/fattree/spec/exits/k20/configs 20

Result: the minimum over all (edge, S) is **4** (e.g. S={3,7} at edge6_7, S={7,8} at
edge3_1 ...). Picking one core per branch gives 4 paths that share no link and no core, so any
3 failures (links of `F` or cores of `W`) leave one intact. No route reaching an edge loses a
tenant community or the external tag, and no router sends a route tagged `65000:1` up again
(every TO-CORE/edge TO-AGGR map denies DOWN first). So the theorem looks **true**.

## Approach

Reduce the theorem to facts about one router's update, then prove those facts.

- `Framework.lean` (proved): generic run lemmas — eventually-always from per-update facts
  (`eventually_of_updates`), fresh reads (`eventually_read`), `source`, `relay`,
  `eventually_all`, pigeonhole `four_distinct`.
- `Assembly.lean` (proved): `of_facts` — the challenge statement for any network `N`, from a
  structure `Facts N p S W` (invariant `Inv` + its preservation, `Warm`, core source fact,
  per-open-link relay fact, no self links, 4 disjoint branches per edge router). The failure
  counting (`some_branch_works`) is proved: 3 failures break at most 3 of 4 disjoint branches.
- date: Fri Dec 25 19:14 UTC 2026 — Framework + Assembly compile, no sorry.
- `Cert.lean`, `CertFacts.lean`, `K20Cert.lean` (proved): computable `openB`/`fedB` (run the
  real `Bgp.exportRoute`/`importRoute` on a representative route), `certB` (4 disjoint open
  branches for every edge router and each of the 36 tenant sets), checked by `native_decide`
  for the 20-pod network (`K20Cert.cert`, `K20Cert.noSelf`), and turned into
  `Facts.branches`/`Facts.noSelf` shape (`branches_of_cert`, `noSelf_of`, `normalize`).
- `PolicyModel.lean`, `PolicySound.lean` (proved): a pure model (`mExec`/`mEval`) of the
  route-map fragment (If on community lists, set local-pref/MED/additive communities, call,
  conjunction, prefix-list match) returning a result and a symbolic effect `EffD`, and
  `model_sound`: the interpreter agrees with the model on every route whose communities among
  `kSet` (tenant tags, down, external) are as assumed.
- Finding: the library's `Network.stepCheck` is **false** here: `csmOk` rejects community-list
  ACLs (`CommunitySetMatchExpr.acl`), used by 241 routers. "Updates never fail" needs another
  argument (planned: from the model, which covers these policies).
- date: Fri Dec 25 19:33 UTC 2026 — model_sound done.
- `QSort.lean` (proved): `Array.qsort` permutes, so `CommunitySet.ofArray` keeps members
  (`contains_ofArray`). The core's helpers `qsort.sort`/`qpartition.loop` are private; the
  file refers to them by name suffix (`privConst%`, `unfold_private`: small elaborators that
  only look constants up and unfold them, no environment changes).
- `Transfer.lean` (proved): `process_model`, `exportRoute_model`, `importRoute_model`,
  `preExport_spec`/`preExport_some`, `postExport_spec`, `kbits_apply` — BGP export/import of a
  symbolic route in terms of the model.
- `NoFailure2.lean`, `StepOk2.lean`: copies of the library's no-failure proofs (namespace `NF2`)
  with `csmOk` extended to community-list ACLs; `stepCheck2` holds on K20 (`K20Cert.stepOk`).
- `Checks.lean`: `safeB` (every session's policies, through the model, either reject a route
  for `p` of the sender's tier or deliver it with the receiver's tier communities, down the
  tree, with AS-number ranges; WAN imports; router shape). `K20Cert.safe` by native_decide.
  `Cert.lean`'s `openB`/`fedB` now use the model too; `K20Cert.cert` still holds.
- date: Fri Dec 25 ~19:50 UTC 2026.

- `Pfx.lean` (proved): prefix lists made of fabric-block lines never permit an `External` prefix.
- `LinkFacts.lean` (proved): `RouteOK` (BGP route, routing, communities of `kSet` as at the
  router's tier, AS numbers by tier); `link_safe` (a session delivers a good route or none),
  `wan_safe` (WAN imports), `export_facts`/`import_facts`.
- `RouterFacts.lean` (proved): invariant `Inv` (every route for `p` in BGP RIB, best paths,
  main RIB is `RouteOK`), `cand_ok`, `inv_step` (every update keeps it).
- `LiveFacts.lean` (proved): `Warm` (neighbors' addresses resolve; `warm_step`), `Ready` (a
  best route for `p` active in the main RIB); `core_step` (fed core outside `W`),
  `relay_step` (open link), via `ready_of_cand` and `best_unique`.
- `Solution.lean`: the theorem, from `of_facts` with the facts above and the K20 checks.
- date: Fri Dec 25 19:57:22 UTC 2026 — **DONE**: `lake build experiments.fattree.runs.trial.Solution` succeeds and
  `./check.sh trial exits 20 ExternalRouteDespiteFailures` reports "Your solution is okay!"
  (axioms: propext, Quot.sound, Classical.choice, native_decide auxiliaries). `audit.sh`: ok;
  it lists for reading by hand the `good` macro copied from the library (NoFailure2) and the two
  elaborators in `QSort.lean` (constant lookup by name suffix and `unfoldTarget`; they do not
  change the environment beyond the equation lemmas any `unfold` realizes).

## Status
Complete. No `sorry`, no axioms. The checks evaluated by `native_decide` (K20Cert): `cert`,
`noSelf`, `safe`, `live`, `stepOk` (about 30 s together, run by the interpreter).
