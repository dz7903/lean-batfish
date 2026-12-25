# Fat trees whose links are closed to some tenants

This folder specifies two properties of data-center fat trees, stated in Lean against the LeanBatfish
semantics of their configurations. The fat trees have 4, 20 and 40 pods. Each is a theorem
left as `sorry`, once for each fat tree.

## The networks

A fat tree with `k` pods has three tiers of routers:

| Tier | Routers | Linked to |
| --- | --- | --- |
| edge (top of rack) | `edge<p>_<x>` for pod `p < k`, `x < k/2` | every aggregation router of its pod |
| aggregation | `aggr<p>_<i>` for pod `p < k`, `i < k/2` | every edge router of its pod, and the cores `c` with `c / (k/2) = i` |
| core | `core<c>` for `c < (k/2)²` | the aggregation router `c / (k/2)` of every pod |

| `k` | Routers | Links | Folder |
| ---: | ---: | ---: | --- |
| 4 | 20 | 32 | `exits/k4/` |
| 20 | 500 | 4000 | `exits/k20/` |
| 40 | 2000 | 32000 | `exits/k40/` |

Each folder holds the Cisco IOS configurations (`configs/`), Batfish's model of them (`export/`)
and `Model.lean`, which defines the network: `FatTree.Exits.K4.network` for 4 pods, and likewise
for the others.

Every router runs eBGP, in its own private AS, with one session per link:

| Router | AS |
| --- | --- |
| `core<c>` | 4200100000 + `c` |
| `aggr<p>_<i>` | 4200000000 + 1000·`p` + 100 + `i` |
| `edge<p>_<x>` | 4200000000 + 1000·`p` + 200 + `x` |

Every router announces its loopback (`172.16.0.0/16`), and every edge router also announces its
server subnet `10.<p>.<x>.0/24`. Every core also has a BGP
neighbor outside the network, a WAN router in AS 64500, which is not part of the snapshot.

## The policy

There are 8 tenants. Communities say whom a route is for and where it has been; no policy on a
link of the fabric matches a prefix or an AS path.

* **Tenants.** A route for tenant `t` carries `65100:<t>`. An edge router's servers belong to one
  or two tenants, and it tags what it announces with their communities.
* **Closed links.** Some links are closed to one or two of the tenants: a route that carries the
  community of one of them does not cross the link, in either direction.
* **Down.** A route is tagged `65000:1` when it goes down a link (core to aggregation, aggregation
  to edge) and is never sent up again.
* **The WAN.** Cores refuse the fabric's own prefixes and its internal marks from the WAN, add
  `65003:1` to what they accept, and announce to the WAN nothing that carries it. The communities
  of tenants on an announcement say whom it is for.

The configurations were written over the years in three ways, router by router: one refuses the
tenants a link is closed to one by one, one refuses them through a single community list, and one
does not send their routes in the first place, in which case the neighbor does not check again.
They also differ in the preferences they set and in the attributes they add on the way.

Which links are closed to which tenants is stated by the route maps only.

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the fat tree's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from the
states it reads of the other routers and from what it receives from outside the network. The
semantics follows Batfish's.

## The properties

`Spec.lean` gives the vocabulary, `Properties/` the requirement on the states of the routers, and
`exits/Challenges/K<k>/` the theorems.

| File | Theorem | Statement |
| --- | --- | --- |
| `ExternalRoute` | `external_route` | when the WAN announces a prefix at every core, every edge router ends up with a route for it, and every route any router selects for it is marked as external and keeps its tenants |
| `ExternalRouteDespiteFailures` | `external_route_despite_failures` | the same, when links between routers fail and announcements are missing at some cores, at most 1, 3 and 7 of them together at 4, 20 and 40 pods |

The prefix, the one or two tenants it is announced for, and everything else in the announcements (AS
path, other communities, MED, origin) are unknown, and may differ from core to core and from one
update to the next (`Announced`, `InOrder`).

* `EventuallyStable Adm init P` (`LeanBatfish.Theory.System`): `P` holds of the converged state.
  Under every fair schedule (`Schedule.Fair`), and whatever the routers receive from outside
  within `Adm`, `P` holds from some time on.
* `EventuallyStableExcept F Adm init P`: the same under every schedule that is fair except on the
  links in `F` (`Schedule.FairExcept`): on those links, what a router reads of its neighbor may
  stay old forever or come back from time to time.

## Building and evaluating

```sh
lake build experiments.fattree.spec.exits.Challenges.K4.ExternalRoute
```

The models are prebuilt. Building one takes a few seconds for 4 pods and several minutes for 20
and 40 pods (40 pods needs about 14 GB of memory). Definitions of the model can be evaluated
(`#eval`, `decide`, `native_decide`).
