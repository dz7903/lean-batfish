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

## What happened (2026-12-25)

| Pods | A | B | C |
|---|---|---|---|
| 4 | accepted, 19 min, $6.50 | accepted, 17 min, $5.67 | accepted, 69 min, $24.96 |
| 20 | accepted, 27 min, $6.78 | accepted, 42 min, $9.39 | not accepted, 26 min, $7.14 |
| 40 | not accepted (check timed out), 172 min, $17.26 | not accepted, 55 min, $5.47 | not accepted, 144 min, $16.11 |

* **Enumeration scaled further than predicted.** A and B computed the route lists destination by
  destination (`blockRouterCheck`), split into 40 modules, at 20 pods (200 destinations) without
  trouble. At 40 pods A wrote the same proof for 800 destinations at 40 to 70 CPU seconds each, not the 2 to
  5 minutes assumed above. Its official check passed the harness's limit of 3 hours and is recorded as
  not accepted; left running, it ended after about 6.5 hours (including a pause of under an hour and a stretch
  with less CPU) with "Your solution is okay!" (`check-after-timeout.log`).
* **B at 40 pods** measured more than 140,000 routes for one destination, judged enumeration too
  expensive and stopped without a proof. A's late verdict shows that the approach could work.
* **C did not profit.** Its interfaces were relative to the destination, as hoped, but it failed at 20 and
  40 pods. Two obstacles: the library refused community lists of several entries, which one of
  the three styles writes (nobody knew when the network was designed); and its way of saying that a path avoids
  the receiver's AS needed about one solver condition per link. The first is a gap of the library, the
  second a matter of solver work and of how the condition is written.
  Group C's reruns with the gap closed are on the branch
  `experiment-fattree-community-lists`; they failed too.
* The same gap made `Network.stepCheck` false, so A and B copied the library's proof that updates never fail and
  extended it.
* The refuting case above (computing on a small abstraction) did not occur here; plain
  enumeration was enough.

Times: one trial per cell, so small differences mean little. On 2026-12-25 image builds and A's leftover
40-pod check shared the machine with running trials for some hours, so wall times of that day are not
exact.

Data: `history/run-unknowns/`.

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
