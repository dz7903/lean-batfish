# Fat trees with tenants: models and fault tolerance

This folder specifies a question about data-center fat trees, stated in Lean against the
LeanBatfish semantics of their configurations: how many failed links does the network
survive? The fat trees come in three sizes and two configurations. For each, a number is left
to define and two theorems about it are left as `sorry`.

## The networks

A fat tree with `k` pods (Al-Fares et al., SIGCOMM 2008) has three tiers of routers:

| Tier | Routers | Linked to |
| --- | --- | --- |
| edge (top of rack) | `edge<p>_<x>` for pod `p < k`, `x < k/2` | every aggregation router of its pod |
| aggregation | `aggr<p>_<i>` for pod `p < k`, `i < k/2` | every edge router of its pod, and the cores `c` with `c / (k/2) = i` |
| core | `core<c>` for `c < (k/2)²` | the aggregation router `c / (k/2)` of every pod |

| `k` | Routers | Links | Folders |
| ---: | ---: | ---: | --- |
| 4 | 20 | 32 | `<assignment>/k4/` |
| 12 | 180 | 864 | `<assignment>/k12/` |
| 20 | 500 | 4000 | `<assignment>/k20/` |

Each folder holds the Cisco IOS configurations (`configs/`), Batfish's model of them
(`export/`) and `Model.lean`, which defines the network: `Tolerance.Light.K4.network` for the
assignment `light` and 4 pods, and likewise for the others.

Every router runs eBGP, in its own private AS, with one session per link:

| Router | AS |
| --- | --- |
| `core<c>` | 4200100000 + `c` |
| `aggr<p>_<i>` | 4200000000 + 1000·`p` + 100 + `i` |
| `edge<p>_<x>` | 4200000000 + 1000·`p` + 200 + `x` |

Every router announces its loopback (`172.16.0.0/16`), and every edge router also announces
its server subnet `10.<p>.<x>.0/24`.

## Tenants and the policy

The data center hosts four tenants. Every edge router has the servers of one tenant, and
every link is *closed* to some of the tenants: it carries no route of theirs, in either
direction. Which tenant an edge router hosts and which tenants a link is closed to differ from
router to router and from link to link; the two assignments, `light` and `heavy`, differ in
how many links are closed. The configurations are the specification of an assignment: they say
which links a route may take.

The routing policy enforces the assignment with BGP communities only. No route map matches a
prefix or an AS path. The route maps are in the configurations, with comments:

| Community | Meaning | Used by |
| --- | --- | --- |
| `65100:<t>` | the route was announced by an edge router of tenant `t` | an edge router tags what it announces; a router refuses, from each neighbor, the routes of the tenants the link to that neighbor is closed to (one route map per neighbor) |
| `65000:1` | the route has gone down a link (core to aggregation, aggregation to edge) | routers tag what they send down, and never send or accept such a route up again |

An aggregation router also prefers the routes of its own edge routers (local preference 200)
to those from cores (100).

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the fat tree's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from
the states it reads of the other routers and from what it receives from outside the network.
The semantics follows Batfish's. The networks have no BGP neighbors outside them, so the
routers receive nothing (`Quiet`).

## The question

`Spec.lean` gives the vocabulary, for any network `N`: routers and their tiers (`hostOf`,
`tier`, `IsEdge`), links (`Link`, `bothWays`), the destination (`dst`, the server subnet
10.0.0.0/24 of `edge0_0`), what a router selects for it (`Selects`), and fault tolerance:

* `EventuallyStableExcept F Adm init P` (`LeanBatfish.Theory.System`): the requirement `P` on
  the routers' states holds from some time on, under every schedule that is fair except on the
  links in `F` (`Schedule.FairExcept`): on those links, what a router reads of its neighbor may
  stay old forever or come back from time to time.
* `Tolerates N P f`: the network tolerates `f` failed links for `P`. Whichever links fail, as
  long as they are at most `f`, `P` is eventually stable.

`Properties/Reach.lean` defines the requirement: every edge router selects a BGP route for the
destination.

`<assignment>/Challenges/K<k>/FaultTolerance.lean` asks for the network's fault tolerance, the
largest number of failed links it tolerates:

| | In `Tolerance.<Assignment>.K<k>` | |
| --- | --- | --- |
| to define | `tolerance : Nat` | the fault tolerance, a number that Lean computes (`#eval` prints it) |
| to prove | `tolerates` | the network tolerates `tolerance` failed links |
| to prove | `not_more` | the network does not tolerate `tolerance + 1` failed links |

A fat tree with `k` pods in which every link is open tolerates `k/2 - 1` failed links, since an
edge router has `k/2` links. With closed links the number is smaller, and it depends on the
assignment.

## Building and evaluating

```sh
lake build experiments.tolerance.spec.light.Challenges.K4.FaultTolerance
```

Building a model takes a few seconds for 4 and 12 pods and about a minute for 20 pods.
Definitions of the model can be evaluated (`#eval`, `decide`, `native_decide`).
