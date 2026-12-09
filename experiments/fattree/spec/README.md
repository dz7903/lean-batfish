# Fat trees: models and properties

This folder specifies four properties of data-center fat trees, stated in Lean against the
LeanBatfish semantics of their configurations. The fat trees come in four sizes and are
configured under four routing policies. Each property is a theorem left as `sorry`, once for
each fat tree.

## The networks

A fat tree with `k` pods (Al-Fares et al., SIGCOMM 2008) has three tiers of routers:

| Tier | Routers | Linked to |
| --- | --- | --- |
| edge (top of rack) | `edge<p>_<x>` for pod `p < k`, `x < k/2` | every aggregation router of its pod |
| aggregation | `aggr<p>_<i>` for pod `p < k`, `i < k/2` | every edge router of its pod, and the cores `c` with `c / (k/2) = i` |
| core | `core<c>` for `c < (k/2)²` | the aggregation router `c / (k/2)` of every pod |

| `k` | Routers | Links | Folders |
| ---: | ---: | ---: | --- |
| 4 | 20 | 32 | `<policy>/k4/` |
| 12 | 180 | 864 | `<policy>/k12/` |
| 20 | 500 | 4000 | `<policy>/k20/` |
| 40 | 2000 | 32000 | `guarded/k40/`, `plain/k40/` |

Each folder holds the Cisco IOS configurations (`configs/`, written by
`experiments/fattree/generate.py`), Batfish's model of them (`export/`, written by
`tools/export.py`) and `Model.lean`, which defines the network: `FatTree.Guarded.K4.network`
for the policy `guarded` and 4 pods, and likewise for the others.

Every router runs eBGP, in its own private AS, with one session per link:

| Router | AS |
| --- | --- |
| `core<c>` | 4200100000 + `c` |
| `aggr<p>_<i>` | 4200000000 + 1000·`p` + 100 + `i` |
| `edge<p>_<x>` | 4200000000 + 1000·`p` + 200 + `x` |

Every router announces its loopback (`172.16.0.0/16`), and every edge router also announces
its server subnet `10.<p>.<x>.0/24`.

## The policies

The routing policies are in the configurations, with comments.

| Policy | What the routers do |
| --- | --- |
| `plain` | Nothing: no route map, no community. A router passes on whatever it selects, and BGP's own rules decide: the shortest AS path wins, and a router refuses a path that has its own AS. |
| `guarded` | The fabric enforces valley-free routing. A route is tagged with the community `65000:1` when it goes down a link and is never sent up again; routers accept only what their neighbors should send (prefix lists, an AS-path list); routes from below are preferred; and one aggregation router, `aggr0_1`, is being drained: it prepends its AS three times. |
| `open` | `guarded`, and every core has a BGP neighbor outside the network: a WAN router in AS 64500, which is not part of the snapshot and may announce anything. Cores refuse the fabric's prefixes and AS numbers from the WAN, replace the communities of what they accept by `65003:1`, prefer it less than anything from inside, and announce only server subnets to the WAN. |
| `irregular` | `guarded` without its symmetry. Pods 1, 6, 11 and 16 keep legacy 2-byte AS numbers (646xx, 647xx, ...); the first aggregation router of pods 2, 5, 8, ... is drained too, by one or two prepended ASes; some edge routers prefer their pod's first aggregation router; some cores set a MED; pods 2, 7, 12 and 17 add a community of their own; and a few links between cores and aggregation routers are absent (1 of 32 links at 4 pods, 17 of 864 at 12 pods, 81 of 4000 at 20 pods). |

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the fat tree's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from
the states it reads of the other routers and from what it receives from outside the network.
The semantics follows Batfish's; LeanBatfish's simulator computes the same RIBs and FIBs as
Batfish on these snapshots.

Under `plain`, `guarded` and `irregular` the network has no BGP neighbors outside it, so the
routers receive nothing (`Quiet`). Under `open` the cores' WAN neighbors announce anything, and
may change what they announce at every update (`Open`).

## Stating properties

`Spec.lean` gives the vocabulary, for any network `N`: routers and their tiers (`hostOf`,
`tier`, `IsEdge`, `tierOfAs`), links (`Link`, `bothWays`), what comes from outside (`Quiet`,
`Open`), the destination (`dst`, the server subnet 10.0.0.0/24 of `edge0_0`), what a router
selects for it (`Selects`), routes that `edge0_0` originated (`FromOrigin`), and valley-free
routes (`ValleyFree`).

A property has a *requirement* on the states of the routers, and is stated in one of two
forms (`LeanBatfish.Theory.System`):

* `EventuallyStable Adm init P`: `P` holds of the converged state. Under every fair schedule
  (`Schedule.Fair`: every router updates infinitely often, and what it reads of other routers
  eventually becomes arbitrarily recent), and whatever the routers receive from outside within
  `Adm`, `P` holds from some time on.
* `EventuallyStableExcept F Adm init P`: the same under every schedule that is fair except on
  the links in `F` (`Schedule.FairExcept`): on those links, what a router reads of its neighbor
  may stay old forever or come back from time to time.

## The properties

`Properties/<Name>.lean` defines each requirement and explains it;
`<policy>/Challenges/K<k>/<File>.lean` states the theorem for the fat tree with `k` pods under
the policy. Every policy has the same four challenges, with the same file and theorem names:

| | File | Theorem | Form |
| --- | --- | --- | --- |
| R | `Reach` | `reach` | eventually stable |
| RF | `ReachDespiteFailures` | `reach_despite_failures` | eventually stable, for each set of at most `k/2 - 1` failed links |
| V | `ValleyFree` | `valley_free` | eventually stable |
| VF | `ValleyFreeDespiteFailures` | `valley_free_despite_failures` | eventually stable, for each set of at most `k/2 - 1` failed links |

The theorem of `guarded` at 4 pods is `FatTree.Guarded.K4.reach`, and likewise for the others.
What a challenge asks depends on the policy:

| | `guarded`, `irregular` | `plain` | `open` |
| --- | --- | --- | --- |
| Setting | `Quiet` | `Quiet` | `Open` |
| R | every router reaches the destination (`Reach`) | the same | every router reaches the destination, and selects for it only routes that `edge0_0` originated (`ReachOrigin`) |
| RF | every edge router reaches the destination when links fail (`ReachDespiteFailures`) | the same | every edge router does, and no router selects a route for the destination that `edge0_0` did not originate (`ReachOriginDespiteFailures`) |
| V | R, and every route any router selects is valley-free (`ValleyFree`) | R, and every route an edge router selects is valley-free (`EdgeValleyFree`) | as `guarded` |
| VF | RF, and every route any router selects is valley-free (`ValleyFreeDespiteFailures`) | RF, and every route an edge router selects is valley-free (`EdgeValleyFreeDespiteFailures`) | as `guarded` |

Two of these differences are forced by the policies:

* Under `plain` nothing keeps a route from going down and up again. Without failures every
  router still selects a shortest path, which is valley-free. With a failed link an
  aggregation router or a core can be left with valley paths only, so V and VF ask valley-free
  routes of the edge routers: an edge router always keeps a shortest path, because its pod
  offers `k/2` link-disjoint ones.
* Under `open` a neighbor outside may announce the destination itself. A router that selected
  such a route would have a route and still not reach the destination, so R and RF also ask
  where the selected routes come from. V and VF need no change: a valley-free route passes
  through routers of the fabric only.

## Building and evaluating

```sh
lake build experiments.fattree.spec.guarded.Challenges.K4.Reach
```

Building the models takes a few seconds for 4 pods, about 30 seconds for 12 pods and several
minutes for 20 and 40 pods (40 pods needs about 14 GB of memory). Definitions of the model can
be evaluated (`#eval`, `decide`, `native_decide`).
