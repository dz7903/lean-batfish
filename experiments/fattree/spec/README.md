# Fat trees whose links are closed to some classes of AS paths

This folder specifies a property of data-center fat trees, stated in Lean against the LeanBatfish
semantics of their configurations. The fat trees have 4 and 20 pods. It is a theorem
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
| 4 | 20 | 32 | `paths/k4/` |
| 20 | 500 | 4000 | `paths/k20/` |

Each folder holds the Cisco IOS configurations (`configs/`), Batfish's model of them (`export/`)
and `Model.lean`, which defines the network: `FatTree.Paths.K4.network` for 4 pods, and likewise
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

What the WAN announces is classed by its AS path: who originated it, and through whom it came. There
are 8 classes. `Spec.lean` defines them (`classRegex`), by regular expressions on the path.

* **Closed links.** Every link is closed to one or two of the classes: a route whose AS path is in one
  of them does not cross the link, in either direction.
* **Down.** A route is tagged `65000:1` when it goes down a link (core to aggregation, aggregation
  to edge) and is never sent up again.
* **The WAN.** Cores refuse from the WAN the fabric's own prefixes, its internal marks and paths
  through its ASes, add `65003:1` to what they accept, and announce to the WAN nothing that carries
  it.

The configurations were written over the years in four ways, router by router. One refuses the
classes a link is closed to one by one, one refuses them through a single AS-path list, one accepts
what a single AS-path list permits after its first lines have denied them, and one does not send
such routes in the first place, in which case the neighbor does not check again. Each also writes
the classes with regular expressions of its own. They are meant to agree with `classRegex` on the paths
that occur in the fabric. They also differ in the preferences they set and in the attributes they
add on the way.

Which links are closed to which classes is stated by the route maps only.

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the fat tree's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from the
states it reads of the other routers and from what it receives from outside the network. The
semantics follows Batfish's.

## The properties

`Spec.lean` gives the vocabulary, `Properties/` the requirement on the states of the routers, and
`paths/Challenges/K<k>/` the theorem.

| File | Theorem | Statement |
| --- | --- | --- |
| `ExternalRoute` | `external_route` | when the WAN announces a prefix at every core, over AS paths of one class, every edge router ends up with a route for it, and every route any router selects for it is marked as external and stays in its class |

The prefix, the class, the AS paths and everything else in the announcements (communities, MED, origin)
are unknown, and all but the prefix and the class may differ from core to core and from one update
to the next (`Announced`, `InOrder`).

* `EventuallyStable Adm init P` (`LeanBatfish.Theory.System`): `P` holds of the converged state.
  Under every fair schedule (`Schedule.Fair`), and whatever the routers receive from outside
  within `Adm`, `P` holds from some time on.

## Building and evaluating

```sh
lake build experiments.fattree.spec.paths.Challenges.K4.ExternalRoute
```

The models are prebuilt. Building one takes a few seconds for 4 pods and several minutes for 20 pods. Definitions of the model can be evaluated
(`#eval`, `decide`, `native_decide`).
