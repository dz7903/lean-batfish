# Rerun of group C with community lists of several entries supported

This branch reruns the two trials that group C failed in the experiment "every destination at
once" (branch `experiment-fattree-all-destinations`), at 20 and 40 pods, with a gap of the library
closed. Everything else is that experiment's, described below: networks, theorems, rules, prompt,
budget, model. The first results stay on that branch.

**The gap.** Batfish turns a Cisco `ip community-list` with several entries into a
`CommunitySetMatchExpr.acl`. The generator's style `block` writes such lists; that the library did
not handle them was not known when the networks were designed. Two parts of the library refused them:

* `Policy.csmOk`, and through it `Network.stepCheck` and `update_ok` ("updates never fail"):
  false for the network. This met every group; A and B copied and extended the library's proof.
* `Staged.rSetMatch`, the resolver behind `link_classes`: 575 of 8,000 sessions unsupported at 20
  pods, 4,616 of 64,000 at 40 (counted by the agents). This met group C only, whose rules require
  the solver for every link.

**The change** (`LeanBatfishLib`, nothing else): `rSetLines` resolves the lines of such a list to a
test of the residual language, proved by `setLines_sound`; `csmOk` accepts a list whose lines
cannot fail, proved in `csm_ok`. Both use only the standard axioms.

**Checked before the trials**: every session resolves (64 of 64 at 4 pods, 8,000 of 8,000 at 20);
`stepCheck` is true at both sizes; `link_classes` proves the link tables of the accepted 4-pod
solution of group C with its two hand-made exceptions removed, and the invariant of the failed
40-pod trial on 1,200 sessions of the 20-pod network whose receiver has such a list.

**Not changed**: the failed 40-pod trial named another obstacle, that the condition of a class
cannot say that a path avoids the receiver's AS unless the label says who the receiver is. The
accepted 4-pod solution got around it by turning the abstraction of identifiers off. So the rerun
may still fail.

**Reading the results**: group C now has a check that A and B had to prove again themselves
(`stepCheck`), so its times are not directly comparable with theirs at these sizes; whether it
proves the theorem is.

```sh
harness/build-images.sh C && GROUPS_=C harness/selfcheck.sh
FT_MEMORY=40g harness/launch.sh --groups C --sizes 20,40 --prefix lists- --no-skip --after ftd-trials
```

## What happened (2026-12-25)

Both reruns failed, and not because of community lists.

| Pods | Old library | This library |
|---|---|---|
| 20 | not accepted, 26 min, $7.14 | not accepted, 69 min, $17.12 |
| 40 | not accepted, 144 min, $16.11 | not accepted, 75 min, $14.10 |

* 20 pods: the agent estimated about 1.5 hours of solver work for the deliveries, one condition per
  link because each names the receiver's AS; it had not written the CB-graph when it stopped.
* 40 pods: the same loop check on AS paths (about 14,000 classes by its estimate), the table of links still
  being evaluated after 20 minutes, and most of the Lean around it not written; it stopped with 1h45 left.
* One condition per link is not forced by the library: on the external-routes branch the 40-pod
  solution of group C described the paths by one regular expression and did without. Here paths also go up, so
  whether the same trick is enough is open.

Times: one trial per cell, so small differences mean little. On 2026-12-25 image builds and A's leftover
40-pod check shared the machine with running trials for some hours, so wall times of that day are not
exact.

Data: `history/run-unknowns/`.

---

# Every destination at once

One theorem for all the server subnets of a fat tree. In the earlier experiments the destination
was one subnet, and 43 of 56 solutions of group A and 44 of 56 of group B computed the list of all
the routes that every router can hold for it and checked that list. Here the destination is a
variable.

```lean
theorem all_destinations (p x : Nat) (hp : p < 40) (hx : x < 20) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x))
```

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
  matters at 4 pods (8 of 32 links closed; 1,595 of 4,000 at 20 pods, 12,769 of 32,000 at 40).
* A route is tagged `65000:1` when it goes down a link and never goes up again.
* Every router's route maps are written in one of three styles, drawn at random: a clause per closed
  tenant; one community list; or the sender does not send, and the receiver does not check. They
  differ in preferences, MED and added communities.

The configurations have no comments, the workspaces hold neither the generator nor Batfish's
simulation, and `workspace.sh` checks both.

Which links a route may use depends on the tenants of its origin, so the converges-before graph is a
different one for every tenant set, and is rooted at a different router for every destination.

## What we expect (written before the trials)

* **Enumeration does not scale.** At 40 pods there are 800 destinations. Computing the routes for one
  took 2 to 5 minutes in the 40-pod solutions of the last run, so 26 to 63 hours for all, if the cost
  grows linearly. At 4 pods (8 destinations) it still works.
* **C** should profit: its interfaces are predicates already, and a predicate stated relative to the
  destination covers all of them. **A and B** must give up the computed lists and reason about
  the policies by hand, in three styles.
* **B against A**: no difference expected from this alone. Both need the graph relative to the
  destination; B also needs its CB-graph for all of them.
* **What would refute it**: A finds a small abstraction (the tenants and the tier decide everything)
  and computes on that.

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
FT_MEMORY=40g harness/launch.sh          # 9 trials
harness/summarize.py
```
