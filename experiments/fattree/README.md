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
| `normal2-opus-C` | running | | | |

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

**Planned next (written before they ran):** A and C with the normal prompt (`FT_PERSIST=0`, trials with the prefix `normal-`). On the other two
networks A gave up in all three such trials, and C never did. The same is expected here.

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
