# Unknown AS paths

A theorem about routes from outside whose AS path is unknown, on fat trees whose policies read AS paths
through regular expressions. It follows the experiment on unknown external routes (branch
`experiment-fattree-external-routes`), in which groups A and B solved every size by writing an
evaluator of route maps that knew only which of a dozen communities a route carries.

```lean
theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t)
```

Whatever prefix outside the fabric the WAN announces, over whatever AS paths of class `t`, every
edge router ends up with a route for it, and every route any router selects for it stays in the class.

## The network

`generate.py` writes it. A fat tree with `k` pods, eBGP with one AS per router, and a WAN neighbor at
every core that may announce any AS path.

* 8 classes of AS paths (by origin, by transit provider, by consecutive ASes), defined in `spec/Spec.lean` by
  regular expressions.
* **Every** link is closed to one class (4 pods) or to one or two (20 pods), so no proof can keep to links that
  test nothing. Links are moved between zones until every edge router is reachable for every class.
* Routers are of four generations, which write the same intent with different route maps and
  each class with different regular expressions: 30 distinct ones at 4 pods. They agree with the
  specification only on the paths that occur (single ASes, the WAN's first being 64500, after at most three
  of the fabric's). `generate.py --check` compares them on 200,000 random paths, and checks that Batfish
  read every expression as written.
* Marks as before: `65000:1` when a route goes down, `65003:1` on what comes from the WAN.

## What we expect (written before the trials)

* **C** should profit. Whether a path of the class passes a link is a question about regular languages:
  the solver reads the expressions as they are, and the library has them connected to
  `Regex.find`.
* **A and B** cannot list the paths, and no small set of tested communities decides a policy. They
  need, for each of the 30 expressions, that it agrees with the specification's on the paths that
  occur: by hand, expression by expression, or by writing and proving a decision procedure for regular
  expressions against `Regex.find`, on top of the evaluator of route maps.
* **What would refute it**: A writes such a procedure in time, or finds a small abstraction of paths
  (an automaton's state) and computes on it.

## A stress test of A (planned on 2026-12-29, before it ran)

In two trials at 4 pods A stopped after 87 and 66 of its 180 minutes with the facts about regular expressions open.
Stopping is not being unable. So one more trial of A gets a paragraph added to its prompt (`PERSIST` in
`harness/prompt.py`, `FT_PERSIST=1`): use the whole budget, build the decision procedure if it takes one. If A
then succeeds, the advantage of C is one of cost, not of what can be proved in the budget.

## Groups, budget, grading

As in the earlier runs: group A has the specification and the lemmas; B also the CB-graph theory, which its
proof must use; C also the SMT library, with symbolic interfaces, the CB-graph and the solver all
required. One Opus 5.5 agent per trial (`claude-opus-5-5`), 3 hours, 40 million tokens, 6 CPUs, 40 GB,
in a container whose only way out is the Anthropic API; grading in a fresh container without network.

```sh
harness/build-images.sh && harness/selfcheck.sh
FT_MEMORY=40g harness/launch.sh
harness/summarize.py
```
