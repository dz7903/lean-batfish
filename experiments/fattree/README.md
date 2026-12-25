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
