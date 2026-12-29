# A company network whose links are closed to some of the traffic

This folder specifies a property of a company's networks, stated in Lean against the LeanBatfish
semantics of their configurations. There are two networks, with 4 and with 12 regions. The property is a theorem
left as `sorry`, once for each.

## The networks

A network has four tiers of routers:

| Tier | Routers | Linked to |
| --- | --- | --- |
| gateway | `gw<i>` | hubs, and the WAN |
| hub | `hub<r>_<i>`, 2 in each region `r` | 3 gateways, and distribution routers |
| distribution | `dist<r>_<i>`, 3 in each region | the 2 hubs of its region, some also a hub of the next region, and branch routers |
| branch | `br<r>_<i>`, 4 in each region | 2 or 3 distribution routers of its region |

| Regions | Routers | Links | Folder |
| ---: | ---: | ---: | --- |
| 4 | 40 | 98 | `policies/k4/` |
| 12 | 116 | 287 | `policies/k12/` |

Each folder holds the Cisco IOS configurations (`configs/`), Batfish's model of them (`export/`)
and `Model.lean`, which defines the network: `Company.Policies.K4.network` for 4 regions, and likewise
for the other.

Every router runs eBGP, in its own private AS, with one session per link:

| Router | AS |
| --- | --- |
| `gw<i>` | 4200100000 + `i` |
| `hub<r>_<i>`, `dist<r>_<i>`, `br<r>_<i>` | 4200000000 + 1000·`r` + 100, 200, 300 + `i` |

Every router announces its loopback (`172.16.0.0/16`), and every branch router also announces its
office's subnet `10.<r>.<i>.0/24`. Every gateway also has a BGP
neighbor outside the network, a WAN router in AS 64500, which is not part of the snapshot.

## The policy

What the WAN announces is classed in three ways:

* by its AS path, in 4 classes: who originated it, through whom it came (`classRegex` in `Spec.lean`, by regular expressions);
* by its destination, in 4 classes: a block of addresses and a range of prefix lengths (`InDest`);
* by its service, one of 3, given by a community (`serviceTag`).

* **Closed links.** Every link is closed to two kinds of traffic, in both directions. A kind is a class of AS paths, a class of
  destinations, a service, or two of these together: a link may be closed to the paths of class 2 for destinations of class 3 and
  open to either otherwise.
* **Down.** A route is tagged `65000:1` when it goes down a link (towards the branches) and is never sent up again.
* **The WAN.** Gateways refuse from the WAN the network's own prefixes, its internal marks and paths
  through its ASes, add `65003:1` to what they accept, and announce to the WAN nothing that carries
  it.

The configurations were written over the years in four ways, router by router. Three refuse the
kinds a link is closed to by a clause for each, one of these through lists of the link that permit the rest where
that is possible, and one does not send such routes in the first place, in which case the neighbor does not check
again. Each also writes the classes with regular expressions and prefix lists of its own. They are meant to agree
with `classRegex` and `InDest` on the paths and prefixes that occur in the network. They also differ in the preferences they set and in the attributes they
add on the way.

Which links are closed to what is stated by the route maps only.

## The model

`Model.lean` reads Batfish's model of the snapshot (`export/`) and defines `network`: a routing
system (`LeanBatfish.Theory.System`) whose routers are the network's routers. A router's state
is its routing tables (`LeanBatfish.Model.RouterState`); `Router.update` recomputes them from the
states it reads of the other routers and from what it receives from outside the network. The
semantics follows Batfish's.

## The properties

`Spec.lean` gives the vocabulary, `Properties/` the requirement on the states of the routers, and
`policies/Challenges/K<k>/` the theorem.

| File | Theorem | Statement |
| --- | --- | --- |
| `ExternalRoute` | `external_route` | when the WAN announces a prefix of a class of destinations at every gateway, over AS paths of one class and for one service, every branch router ends up with a route for it, and every route any router selects for it is marked as external and stays in its class and service |

The prefix, the classes, the service, the AS paths and everything else in the announcements (other communities, MED,
origin) are unknown, and all but the prefix, the classes and the service may differ from gateway to gateway and from one update
to the next (`Announced`, `InOrder`).

* `EventuallyStable Adm init P` (`LeanBatfish.Theory.System`): `P` holds of the converged state.
  Under every fair schedule (`Schedule.Fair`), and whatever the routers receive from outside
  within `Adm`, `P` holds from some time on.

## Building and evaluating

```sh
lake build experiments.fattree.spec.policies.Challenges.K4.ExternalRoute
```

The models are prebuilt. Building one takes a few seconds for 4 regions and about a minute for 12. Definitions of the model can be evaluated
(`#eval`, `decide`, `native_decide`).
