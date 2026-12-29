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

## What happened at 4 pods

| Trial | Told to use the whole budget | Library | Result | Time | Cost | Lines |
| --- | --- | --- | --- | ---: | ---: | ---: |
| `opus-A` | no | | failed: 3 `sorry`, the facts about regular expressions | 87 min | $30.93 | 3,096 |
| `run2-opus-A` | no | | failed: 6 `sorry`; stopped early by choice | 66 min | $21.19 | 1,943 |
| `persist-opus-A` | **yes** | | **accepted** | 76 min | $37.37 | 4,434 |
| `opus-B` | no | | failed: 3 `sorry`, the same facts | 89 min | $30.66 | 2,929 |
| `opus-C` | no | `5adffd0d` | **accepted** | 53 min | $4.21 | 470 |
| `run2-opus-C` | no | `f2a78375` | **accepted** | 174 min | $10.29 | 490 |
| `v2-persist-opus-C` | yes | `f45ddfab` | **accepted** | 53 min | $4.38 | 274 |

* **The prediction "A cannot do it" is wrong.** Told to use its whole budget, A wrote a verified automaton checker for
  the regular expressions and an evaluator of the route maps, and finished with more than half of its time left. Without
  that sentence it judged the same step out of reach, twice. What is hard for A here is not the theorem but the
  decision to build two theories from nothing.
* **C succeeds each time, for a fifth to a ninth of the money** and about a tenth of the text. But its second run
  took nearly all its time. Most of it went to "timeouts" of the string solvers on conditions that were
  *false*: a digit missing in the interface's AS numbers, then a missing fact about the form of paths. The solvers
  answer "unknown" to such a condition, and the agent raised time limits.
* This led to `Smt/Strings`: a verified procedure for regular languages in place of the string solvers, which answers with
  an AS path when a condition is false. The 14 conditions on which the agent was stuck take seconds, and the wrong
  ones are reported as wrong. Trials with the prefix `v2-` have it.

## What we expect at 20 pods (written on 2026-12-29, before the trials)

500 routers, 4,000 links that go down or up, 64,800 conditions. C and A, both told to use the whole budget. The library
is the version with `Smt/Strings`; it was made faster on this very network (a reference proof, never given to an agent,
builds in 28 minutes on the 6 processors that a trial has), so C's result here is not independent of that work.

* **C** can succeed, but one build of its table takes a sixth of the budget: it must find its mistakes on parts of the table.
* **A** has the same proof to find as at 4 pods, where it took 76 minutes; its checks are computations that grow with the
  number of links. If it succeeds, size is no obstacle to A either.

## What happened at 20 pods

| Trial | Library | Result | Time | Cost | Lines |
| --- | --- | --- | ---: | ---: | ---: |
| `v3-persist-opus-C` | `85af07da` | **accepted** | 75 min | $5.40 | 261 |
| `persist-opus-A` | | **accepted** | 99 min | $41.99 | 4,920 |

* **C** tried its proof on the 4-pod network first; its table of 64,800 conditions was proved at the first attempt, in 30
  minutes. The price and the length are those of 4 pods.
* **A**, told to persist, succeeded as well: a theorem about any network that passes certain checks, and the checks evaluated on
  this one. **Size is no obstacle to A**, nor does it raise its price much ($37 at 4 pods). What A pays for is
  the theory, once, whatever the size.
* The helpers in A's proofs that the audit lists for a reader (here and on the company network) only name private functions of
  Lean's core and of the model, to state theorems about them.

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
