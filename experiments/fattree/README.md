# Group C on external routes, with community lists of several entries supported

This branch runs group C's trials of the experiment "unknown routes from outside" (branch
`experiment-fattree-external-routes`) at 20 and 40 pods with a gap of the library closed.
Everything else is that experiment's, described below: networks, theorems, rules, prompt, budget,
model. One of the four trials had run with the old library and failed (`ExternalRoute` at 20 pods;
its result stays on that branch); the other three had not started and run only here.

**The gap.** The library refused community lists of several entries, in the check that updates never
fail (`Policy.csmOk`, `Network.stepCheck`; all groups) and in the resolver behind `link_classes`
(`Staged.rSetMatch`; group C only). The branch `experiment-fattree-community-lists` describes it, the
change to `LeanBatfishLib` (the same commit, 1c5aef20) and its proof. The failed trial named the
gap for two of its three obstacles; the third was the solver's memory (40 GB) and time on the
links down, which this change does not address.

**Checked before the trials**, in the image: every session resolves (64 of 64 at 4 pods, 8,000 of
8,000 at 20) and `stepCheck` is true at both sizes. Not checked at 40 pods.

**Reading the results**: group C now has a check that A and B had to prove again themselves
(`stepCheck`), so its times are not directly comparable with theirs at these sizes; whether it
proves the theorem is.

```sh
harness/build-images.sh C && GROUPS_=C harness/selfcheck.sh
FT_MEMORY=40g harness/launch.sh --groups C --sizes 20,40 --prefix lists- --no-skip --after ftl-trials
```

## What happened (2026-12-25 and 26)

| Theorem | Pods | Official result | Time, cost |
|---|---|---|---|
| `external_route` | 20 | not accepted; the same check passed with the solver modules built one at a time | 128 min, $20.93 |
| | 40 | **accepted** | 129 min, $30.56 |
| `..._despite_failures` | 20 | not accepted | 173 min, $28.51 |
| | 40 | not accepted | 160 min, $24.50 |

None of the three failures comes from community lists.

* `external_route`, 20 pods: a complete proof. The official check builds the modules in parallel, and
  under that load the solver timed out on 12 conditions. An extra check of the same solution, one solver
  module at a time, passed (`check-extra-sequential.log`). The recorded result stays "not accepted".
* `external_route`, 40 pods: the AS paths are described by a regular language on their rendering ("no
  AS of the fabric"), so the receivers' loop checks need no condition of their own per link (90 hard links
  aside). So an obstacle named by several earlier trials is a matter of the method.
* With failures, 20 pods: out of time. Every solver table passed in the official check (one took 7,041 s),
  but the last file, which the agent never compiled, has errors.
* With failures, 40 pods: everything proved, links and failures included, except two lemmas on what a core
  imports from the WAN (the AS path as a regular expression; the prefix list against `External`). The agent
  stopped with about 20 minutes left. The accepted 40-pod solution proves both facts.

Times: one trial per cell, so small differences mean little. On 2026-12-25 image builds and A's leftover
40-pod check shared the machine with running trials for some hours, so wall times of that day are not
exact.

Data: `history/run-unknowns/`.

---

# Unknown routes from outside

Theorems about a prefix the network has never heard of. In the policy `open` of the earlier run the
WAN could announce anything too, but the cores refused all that mattered, and all 12 solutions of
group A still computed every route. Here the routes that matter are the unknown ones.

```lean
theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S)

theorem external_route_despite_failures ... (F : List links) (W : List cores)
    (hk : F.length + W.length ≤ 7) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S)
```

The requirement: every edge router ends up with a route for `p`, and every route any router selects
for `p` is marked external and keeps the tenants it is for.

## The network

`generate.py` writes it. A fat tree with `k` pods (4, 20, 40), eBGP with one AS per router, and a
policy written with communities only:

* 8 tenants; an edge router's servers belong to one or two of them, and its announcements carry
  their communities (`65100:<t>`).
* 40% of the links are drawn into one of 6 *zones*, each closed to one or two tenants: a route
  carrying the community of one of them does not cross the link. This follows the
  fault-tolerance experiment (branch `experiment-fattree-fault-tolerance`), whose links were closed
  to tenants one by one; zones keep the number of different policies finite, as templates do in
  practice. Links are reopened at random until the theorems hold (`Assignment.missing`), which
  matters at 4 pods (3 of 32 links closed; 1,580 of 4,000 at 20 pods, 12,809 of 32,000 at 40).
* A route is tagged `65000:1` when it goes down a link and never goes up again.
* Every router's route maps are written in one of three styles, drawn at random: a clause per closed
  tenant; one community list; or the sender does not send, and the receiver does not check. They
  differ in preferences, MED and added communities.

The configurations have no comments, the workspaces hold neither the generator nor Batfish's
simulation, and `workspace.sh` checks both.

Every core also has a BGP neighbor outside the network, the WAN. It announces the prefix `p` for the
tenants `S`. The prefix, `S`, the AS path, the other communities, the MED and the origin are all
unknown, and may change at every update and from core to core (`Announced`, `InOrder` in
`spec/Spec.lean`). So the set of links a route may cross, and with it the converges-before graph,
depends on communities that are not in the configurations: there are 36 graphs, one for each set of
one or two tenants.

In the second theorem links fail (`F`) and announcements are missing or come and go at some cores
(`W`), at most `f` together: 1, 3 and 7 at 4, 20 and 40 pods. By `generate.py --facts`, every
edge router is reached over at least `f + 1` planes for every tenant set.

## What we expect (written before the trials)

* **No enumeration of routes**: infinitely many are possible. **C** should profit, since the solver
  handles unknown communities and different ways of writing a route map. **A and B** must reason
  about the policies by hand.
* **`external_route`**: little difference between A and B. The routes only go down, over 3 hops.
* **`external_route_despite_failures`**: **B** should profit from the theorem on link-disjoint chains.
  It covers failed links but not missing announcements, which are failed roots, so B has to
  extend it; A proves its own counting argument, as it did in the fault-tolerance experiment.
* **What would refute it**: A proves one lemma per style of route map, checks the shapes with
  `native_decide`, and computes on the 36 graphs.

## Groups, budget, grading

As in the fat-tree run of December 2026 (`history/run-2026-12/`): group A has the specification and
the lemmas; B also the CB-graph theory, which its proof must use; C also the SMT library, with
symbolic interfaces, the CB-graph and the solver all required. One Opus 5.5 agent per trial
(`claude-opus-5-5`), 3 hours, 40 million tokens, 6 CPUs, in a container whose only way out is the
Anthropic API; grading in a fresh container without network. Differences:

* 40 GB of memory instead of 20: the 40-pod model's input is 1.5 times that of `guarded`, and in
  the fault-tolerance run group C was killed at 20 GB.
* The library is unchanged: none of the optimizations discussed for B and C is in it.
* No reference proof was written. The property at 4 pods is checked against Batfish's
  simulation where it can be, the assignment's connectivity by `generate.py` at every size, and
  the 4-pod trials run first.

```sh
harness/build-images.sh && harness/selfcheck.sh
FT_MEMORY=40g harness/launch.sh          # 18 trials
harness/summarize.py
```
