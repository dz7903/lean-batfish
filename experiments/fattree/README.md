# Unknown AS paths, destinations and services together

A prefix is announced from outside. Its AS path is in one of 4 classes, the prefix itself in one of 4 classes of
destinations, and the announcement is for one of 3 services. Every link is closed to two kinds of traffic, most
of them combinations of two of the three. The property asks for all 48 kinds of traffic at once.

**Why.** On the networks of the branches `experiment-fattree-as-paths` and `experiment-regions-as-paths`, where only the AS path
decides, group A gave up in all of its three trials, but succeeded once it was told to use its whole budget: it wrote and
verified an automaton checker for regular expressions and an evaluator of route maps ($37, 4,434 lines, 76 minutes), as B had
done. One theory can be built from nothing within the budget. Here three are needed: regular languages, sets of prefixes
(blocks, ranges of lengths, lists whose first matching line decides) and communities, and the conditions mix them. The library of
group C has all three; those who do not have it build each of them.

```lean
theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s)
```

## The network

`generate.py` writes it: the company of the other branch, with 4 or 12 regions (40 and 116 routers) in four tiers and links
drawn at random, and other route maps. The routers write the classes in several ways (regular expressions; prefix
lists by one block, by halves, or by a `deny` line for the prefixes that are too long).

**This network is not held out.** The library was improved on it: prefix lists were opaque to the solver before
(`Smt/PrefixBits`), and 2,433 classes of links showed a deadlock and a waste of memory in `link_classes`. A reference
proof of the conditions on the links exists (never given to an agent): 2,532 classes, 8 minutes on 14 processors.

## What we expect (written before the trials)

* **A** gives up, as before, when it is not told to go on. Told to use its whole budget (`FT_PERSIST=1`), it may
  still run out of time: it needs about 75 minutes for the regular expressions alone.
* **B** does as A: its library is about the frame of the proof, not about the policies.
* **C** succeeds. What could go wrong: 48 cases times 98 links are many conditions if the facets are not chosen well,
  and the solving then takes most of the budget.
* **What would refute it**: C fails as well, or A succeeds for a similar price.

## What happened at 4 regions

The trials `persist-` were told to use their whole budget (`FT_PERSIST=1`), those with `normal-` were not.

| Trial | Result | Time | Cost | Lines |
| --- | --- | ---: | ---: | ---: |
| `persist-opus-A` | **accepted** | 131 min | $57.69 | 4,780 |
| `persist-opus-B` | **accepted** | 82 min | $31.17 | 4,581 |
| `persist-opus-C` | **accepted** | 86 min | $6.13 | 532 |
| `normal-opus-A` | failed: 4 `sorry`; stopped by choice | 46 min | $7.64 | 716 |
| `normal-opus-C` | not accepted, **cut off by the harness** (see below) | 22 min | $3.16 | 4,307 |
| `normal2-opus-C` | **accepted** | 53 min | $3.27 | 371 |

* **The hope that three theories exhaust A's budget is refuted.** A built all three (an evaluator of route maps, an automaton
  checker for regular expressions, a decision procedure for prefix lists) with 49 minutes left.
* What the third theory does is raise A's price: $37 on the fat tree and $48 on the company network, where only the AS path
  decides, $58 here. C's does not follow: $4 to $10 there, $6 here. These are single runs.
* **B** wrote the same three theories as A, but had the frame of the proof from its library (`PrefixProof`): about half of A's
  price, five times C's.

* **A with the normal prompt gave up**, after a quarter of its time. What it left open is the passage of one route through the
  route maps: "several more days of work", in its words, for an analysis of policies that holds for every route and facts
  about regular expressions on arbitrary paths. The persistent A did all of its proof in 131 minutes.

* **The harness cut off `normal-opus-C`.** The agent ended its turn to wait for its build, and the harness took that for its
  final answer. The official check of what was there: all 48 cases of the links' conditions passed, and the last file, which the agent had
  not been able to compile yet, has an error of one line (a tactic, `exacts`, that needs Mathlib). It counts as not
  accepted and was not repaired. How to count it was decided before the check ended: if it failed, a rerun with the harness
  fixed (`normal2-`). No other trial of the three networks ended this way.

**Planned before they ran:** A and C with the normal prompt (`normal-`). On the other two networks A gave up in all three such
trials, and C never did. The same was expected here, and happened, apart from the trial that the harness cut off.

## All three networks together

20 trials on the networks of `experiment-fattree-as-paths` (4 and 20 pods), `experiment-regions-as-paths` and this branch:

| Group | Normal prompt | Told to use the whole budget | Price of an accepted proof | Lines |
| --- | --- | --- | --- | --- |
| A | 0 of 4 | 4 of 4 | $37 to $58 | 4,434 to 5,755 |
| B | 1 of 2 | 1 of 1 | $28 to $31 | 3,696 to 4,581 |
| C | 4 of 5 (one cut off by the harness) | 4 of 4 | $3 to $10 | 261 to 532 |

* **Where A does badly:** the routes have attributes that are unknown and that the policies test, above all AS paths matched by regular
  expressions. Then no finite set of routes stands for all, and A must build a symbolic theory of the policies, with its proofs of
  soundness, before it can begin. With the normal prompt it judges that out of reach and stops.
* **It is not that A cannot.** Told to go on it built the theory every time. Neither a third theory nor 500 routers
  stopped it. The advantage of C is in price (on average $5.88 for an accepted proof, A $46.16: about an eighth) and in finishing without being pushed.
* **Limits.** One model (Opus 5.5), few trials in each cell, one property. The library of C was developed on two of the
  networks; on the third, held out, it succeeded with the version frozen before. What developing the library cost is not in C's price.

## Groups, budget, grading

As in the earlier runs: group A has the specification and the lemmas; B also the CB-graph theory, which its
proof must use; C also the SMT library, with symbolic interfaces, the CB-graph and the solver all
required. One Opus 5.5 agent per trial (`claude-opus-5-5`), 3 hours, 40 million tokens, 6 CPUs, 40 GB,
in a container whose only way out is the Anthropic API; grading in a fresh container without network.

```sh
harness/build-images.sh && harness/selfcheck.sh
FT_MEMORY=40g harness/launch.sh --sizes 4
harness/summarize.py
```
