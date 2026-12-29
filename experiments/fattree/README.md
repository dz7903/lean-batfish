# Unknown AS paths in another network (held out)

The same question as on the branch `experiment-fattree-as-paths` (a prefix announced from outside over unknown AS
paths of one class, links closed to classes, regular expressions written in several ways), on a network that
played no part in the work on the library.

**Why.** The library of groups B and C was improved on the 4-pod fat tree of that branch: C's success there could
be due to a library fitted to it. Here the library is frozen (commit `f2a78375`), and the network, its
classes and its regular expressions were written afterwards, before anything was tried on them.

```lean
theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t)
```

## The network

`generate.py` writes it: a company with 4 or 12 regions (40 and 116 routers) in four tiers, gateways, hubs, distribution
and branch routers, with links drawn at random between adjacent tiers. It is not a fat tree: routers of a tier have
different numbers of links, some lead to the next region, and routes go down three links instead of two. Every
link is closed to one of 6 classes of AS paths, unlike those of the other network: by the provider next to the WAN, by the
length of the path, by the number of digits of the origin, by a range of origins, by two ASes in either order.

## What we expect (written before the trials)

* **A and B** fail, or need much more than C: they prove the frame of the proof and are left with the regular expressions, as
  at 4 pods of the fat tree.
* **C** succeeds in less time and for less money than A spends. What could go wrong: expressions with an empty
  alternative or optional groups, which no one has tried on the solvers, and four tiers of interfaces.
* **What would refute it**: C fails as well (then the library was fitted to the fat tree), or A succeeds.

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

## Later trials

The first trials (prefix none) ran with the library frozen at `f2a78375`. Trials with the prefix `v2-` run with a later
version, improved on the other networks (`experiment-fattree-as-paths`, `experiment-policies`) and not on this one.
