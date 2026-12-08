# Fat trees: models and properties

This folder specifies four properties of four data-center fat trees, stated in Lean against
the LeanBatfish semantics of their configurations. Each property is a theorem left as
`sorry`, once for each fat tree.

## The networks

A fat tree with `k` pods (Al-Fares et al., SIGCOMM 2008) has three tiers of routers:

| Tier | Routers | Linked to |
| --- | --- | --- |
| edge (top of rack) | `edge<p>_<x>` for pod `p < k`, `x < k/2` | every aggregation router of its pod |
| aggregation | `aggr<p>_<i>` for pod `p < k`, `i < k/2` | every edge router of its pod, and the cores `c` with `c / (k/2) = i` |
| core | `core<c>` for `c < (k/2)²` | the aggregation router `c / (k/2)` of every pod |

| `k` | Routers | Links | Folder |
| ---: | ---: | ---: | --- |
| 4 | 20 | 32 | `k4/` |
| 12 | 180 | 864 | `k12/` |
| 20 | 500 | 4000 | `k20/` |
| 40 | 2000 | 32000 | `k40/` |

Each folder holds the Cisco IOS configurations (`configs/`, written by
`experiments/fattree/generate.py`), Batfish's model of them (`export/`, written by
`tools/export.py`) and `Model.lean`, which defines `FatTree.K<k>.network`.

Every router runs eBGP, in its own private AS, with one session per link:

| Router | AS |
| --- | --- |
| `core<c>` | 4200100000 + `c` |
| `aggr<p>_<i>` | 4200000000 + 1000·`p` + 100 + `i` |
| `edge<p>_<x>` | 4200000000 + 1000·`p` + 200 + `x` |

Every router announces its loopback (`172.16.0.0/16`), and every edge router also announces
its server subnet `10.<p>.<x>.0/24`. The routing policies are in the configurations, with
comments; they use the communities `65000:1`, `65001:<pod>` and `65002:1`/`65002:2`, prefix
lists, an AS-path list, local preference, and AS-path prepending (`aggr0_1` is being drained
for maintenance).

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the fat tree's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from
the states it reads of the other routers. The network has no BGP neighbors outside it, so the
routers' input from outside is empty (`Quiet`). The semantics follows Batfish's; LeanBatfish's
simulator computes the same RIBs and FIBs as Batfish on these snapshots.

## Stating properties

`Spec.lean` gives the vocabulary, for any network `N`: routers and their tiers (`hostOf`,
`tier`, `IsEdge`, `tierOfAs`), links (`Link`, `bothWays`), the destination (`dst`, the server
subnet 10.0.0.0/24 of `edge0_0`), what a router selects for it (`Selects`), and valley-free
routes (`ValleyFree`).

A property has a *requirement* on the states of the routers, and is stated in one of two
forms (`LeanBatfish.Theory.System`):

* `EventuallyStable Adm init P`: `P` holds of the converged state. Under every fair schedule
  (`Schedule.Fair`: every router updates infinitely often, and what it reads of other routers
  eventually becomes arbitrarily recent), `P` holds from some time on.
* `EventuallyStableExcept F Adm init P`: the same under every schedule that is fair except on
  the links in `F` (`Schedule.FairExcept`): on those links, what a router reads of its neighbor
  may stay old forever or come back from time to time.

## The properties

`Properties/<Name>.lean` defines each property's requirement and explains it;
`Challenges/K<k>/<Name>.lean` states the theorem for the fat tree with `k` pods.

| | Property | Form | Theorem (`k` = 4, 12, 20, 40) |
| --- | --- | --- | --- |
| R | every router reaches the destination | eventually stable | `FatTree.K<k>.reach` |
| V | every router reaches the destination, along valley-free paths only | eventually stable | `FatTree.K<k>.valley_free` |
| RF | every edge router reaches the destination when any `k/2 - 1` links fail | eventually stable, for each set of failed links | `FatTree.K<k>.reach_despite_failures` |
| VF | every edge router reaches the destination, and every router uses valley-free paths only, when any `k/2 - 1` links fail | eventually stable, for each set of failed links | `FatTree.K<k>.valley_free_despite_failures` |

## Building and evaluating

```sh
lake build experiments.fattree.spec.Challenges.K4.Reach
```

Building the models takes a few seconds for 4 pods, about 15 seconds for 12 pods and several
minutes for 20 and 40 pods (40 pods needs about 14 GB of memory). Definitions of the model can
be evaluated (`#eval`, `decide`, `native_decide`).
