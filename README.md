# LeanBatfish

LeanBatfish gives a formal semantics, in Lean 4, to the vendor-independent model that
[Batfish](https://github.com/batfish/batfish) builds from router configurations. Batfish
parses Cisco and Juniper configurations and exports its model as JSON; LeanBatfish reads
that JSON and gives it meaning, so that properties of a real network can be computed and
proved in Lean.

The semantics follows Batfish's own behavior. To check that it does, the simulator in this
repository runs a network to its converged data plane and answers the same questions
Batfish answers: the main routing tables (`routes`), the forwarding tables (`fibs`), the
BGP tables (`bgpRib`), and the IPsec sessions (`ipsecSessionStatus`, `ipsecEdges`). The
answers are compared with Batfish's for the same network (differential testing). On every
network inside the modeled subset (connected, static and aggregate routes, OSPF, IS-IS, BGP
with route reflection, communities, AS-path policies, multipath, add-path and aggregation, and
IPsec and GRE tunnels, on Cisco, Juniper and Arista), the answers match.

The library also gives the network a *dynamic* semantics, after Daggitt and Griffin. Each
router (a VRF of a device) holds routing tables and updates them from its neighbors'
current tables and its configuration (static routes, OSPF, BGP import and export
policies, ...) and brings its IPsec sessions up when its peers' packets get through.
Routers update in any order, on information of any age, and peers outside the network may
announce anything. The data plane computed from the routers' states then changes over time.
In it, packets change as they travel: a router sending into a tunnel wraps the packet in an
outer header (GRE, or IPsec with the negotiated cipher), and the far end unwraps it, so one
can say what a packet looks like on every link. Properties can be stated *at any time* (for every schedule
and every announcement from outside) or about the converged state. The state Batfish
converges to is a stable state of these dynamics on every network but one in the modeled
subset, and synchronous iteration of the dynamics reaches exactly Batfish's answers on
almost all of them.

For example, `networks/example/Properties.lean` proves about Batfish's example
network:

* in the converged state, `host1` reaches `host2`, and AS3 reaches `host1`, but `host1` cannot
  reach AS3's loopbacks;
* whatever the BGP peers outside the network announce, at any time, no router of AS2 ever
  holds a route more specific than `/24` for `host2`'s address (AS1's and AS3's export
  filters protect AS2);
* if AS1 itself misbehaves, a single announcement makes `as2border1` send `host2`'s traffic
  to AS1 (AS2 defines an inbound filter but never applies it).

The "at any time" result follows from a general theorem, proved once: a part of the network
whose originations, adjacencies and incoming policies pass a computable check only ever
holds routes for a given set of prefixes. The incoming policies are checked by an analysis
of routing policies that is proved sound against the policy interpreter.

`networks/ipsec-vpn/Properties.lean` proves about two sites joined by an IPsec tunnel
across a provider they do not trust:

* at any time, for any schedule and announcements, a packet from a router of site A to a
  router of site C is encrypted (from A's gateway to C's gateway) whenever it is in the
  provider's network, and never leaves the network in the clear; nothing is assumed of the
  provider's routers;
* only A's gateway wraps the packet and only C's gateway unwraps it;
* at convergence the tunnel is up and the packets arrive; and without the gateway's route
  into the tunnel they would reach the provider in the clear.

`networks/ipsec-vpn2/Properties.lean` nests two tunnels: sites A and E are joined by a tunnel
whose ends are in two regional networks B and D, and B and D are joined by a tunnel across a
core C. At any time, a packet from A to E is encrypted twice whenever it is in C (by the
site tunnel inside, the region tunnel outside), at least once in B and D, and in the clear
only in the sites; only the four gateways add or remove a layer. Without B's route into the
region tunnel, the packets would cross C encrypted once.

This too follows from a general theorem: routers that route statically go through a few
routing tables, so every way they may forward at any time can be enumerated, while the
other routers are only assumed not to change packets; a property checked on all those ways
holds at every time.

`networks/ipsec-levels` (described in `docs/security-levels.pdf`) tags inner networks with security levels, and proves, from the
configurations, that every inner gateway has an IPsec tunnel set up with an inner gateway of the
same level at each other site that has one (`LeanBatfish/Semantics/SecurityLevels.lean` states it):

* for one level: sites A and E of `networks/ipsec-vpn2`;
* for two sites and two levels: `networks/ipsec-levels/Properties.lean`, with nested tunnels; at
  convergence the tunnels are up;
* for any number of sites, levels and inner networks: `networks/ipsec-levels/Family.lean`, for
  every network whose inner gateways are configured as `tools/ipsec_levels.py` does.
  `networks/ipsec-levels3` is a larger one, with three sites, some of which have several inner
  networks at one level and none at another.

The general case follows from a condition on each gateway alone: that it follows a common plan of
addresses, keys and algorithms.

## How it is organized

- `LeanBatfish` is the specification: the IR types, the strict JSON decoder, and the
  semantics (routing policies, routing tables, OSPF, IS-IS, BGP, forwarding, IPsec). `Theory/`
  defines routing dynamics in general (schedules and link failures, routing systems,
  protocols given by transfer and merge (and every routing system as one), runs, stable states, invariants and eventually
  stable properties, data planes); `Model/` makes a snapshot such
  a system. It holds definitions only, so that properties can be stated against it without
  any proof machinery.
- `LeanBatfishLib` is what is proved, in three parts:
  - `Lemmas/` states what the definitions do, organized like `LeanBatfish`: routing policies
    (`Policy/`: they keep the network, never fail when checked, leave distances and marks
    alone; a sound acceptance analysis), how routes move and are selected (`Routing/`: BGP
    import, export and best-route selection, IS-IS spreading and distances), next-hop
    resolution and forwarding actions (`Forwarding/`), one router's update (`Model/`: it
    succeeds, keeps routes in blocks or ranges, its parts), and runs and data planes
    (`Theory/`: the induction principle for invariants, stable states, paths and checks of
    forwarding by computation).
  - `CBGraph/` holds converges-before graphs, for eventually stable properties of protocols,
    also when links fail: `Indexed`, with several converged predicates per router, such as
    one per prefix; `Chains`, fault tolerance from a certificate of disjoint chains (the easy
    direction of Menger's theorem), checked by `decide` or `native_decide`; and `System`,
    CB-graphs whose conditions are stated on a routing system's update, such as a network's,
    through the system's protocol (`System.toProtocol`).
  - `Methods/` holds the other methods for proving properties of whole networks: routing
    algebras and shortest paths, and invariants of every run computed and checked on a network
    (`BlockSets`, `Confinement`, `Forwarding`), every way static routers may forward at any
    time (`AnyTime`), and tunnels between inner networks from a plan their gateways follow
    (`SecurityLevels`).
- `LeanBatfishSim` is the simulator, an executable of the semantics, with the
  `lean-batfish-sim` command.
- `tests/` holds the unit tests (`lake test`).
- `networks/` holds test networks taken from Batfish's examples, tutorials and tests. Each
  network's directory also holds its Lean model (`Model.lean`, generated) and properties
  proved about it (`Properties.lean`).
- `tools/` has the Python scripts that drive Batfish and compare answers, and
  `ipsec_levels.py`, which writes the configurations of the `ipsec-levels` networks.
- `external/batfish` is a Git submodule: Batfish on our `lean-batfish` branch, which adds
  two things to upstream: static-route flags that the JSON export used to drop, and a
  `fibs` question that lists forwarding-table entries.

The decoder is strict. It understands a chosen subset of Batfish's model, and it rejects
any input that uses something outside that subset, naming the feature. A network is
therefore either simulated with the modeled semantics or refused; it is never simulated
as if an unmodeled feature were absent. The one exception is explicit: a snapshot's
`abstractions.json` may name features to leave out (rib groups, forwarding-table export
policies, VRRP, additional ARP addresses, static routes into other VRFs; see
`LeanBatfish.Decode.Abstraction`), for networks whose studied VRF they do not affect.

## Setup

You need Lean (via `elan`), Docker, Bazel (via `bazelisk`) and `uv`.

```sh
git submodule update --init
lake build                                   # library and simulator
lake test                                    # unit tests

uv venv .venv --python 3.12
uv pip install --python .venv/bin/python -r tools/requirements.txt

tools/batfish/build.sh                       # build Batfish into a Docker image
tools/batfish/run.sh                         # start it on ports 9996/9997
```

## Usage

Export Batfish's view of snapshots: its model, and its answers to the questions we compare.
The export of each of this repository's networks goes next to it, in `networks/<name>/export/`,
and is tracked; the export of any other snapshot (such as Batfish's own tests) goes to
`data/batfish/`, which is not:

```sh
.venv/bin/python tools/export.py networks/example
.venv/bin/python tools/export.py --discover networks external/batfish/networks external/batfish/projects
```

Ask the simulator questions about an exported snapshot:

```sh
.lake/build/bin/lean-batfish-sim answer networks/example/export routes fibs bgpRib
.lake/build/bin/lean-batfish-sim answer networks/ipsec-vpn/export ipsecSessionStatus ipsecEdges
```

Compare the simulator's answers with Batfish's on every exported snapshot:

```sh
.venv/bin/python tools/difftest.py [--verbose] [snapshot-substring ...]
```

Run the dynamic semantics instead of the simulator's engine (synchronous iteration to a fixed
point), or check that the state Batfish converges to is a stable state of the dynamics:

```sh
.venv/bin/python tools/difftest.py --dynamics
.venv/bin/python tools/difftest.py --stable
```

Generate the Lean models of the exported networks; `lake build` then checks them and their
properties:

```sh
.venv/bin/python tools/model.py              # writes networks/<name>/Model.lean
lake build
```

A generated `Model.lean` is one command, `batfish_snapshot Networks.Example from "export"`,
which reads the export next to it when the file is built and defines the snapshot, its
network (`network.system`, `network.dataPlane`) and its converged state. Since the exports
are tracked, building the models needs neither Batfish nor Docker. Proofs about a
concrete network evaluate the semantics with `native_decide`.

Ask what the network sends to BGP peers outside it, or what each router does with a packet,
at the fixed point of the dynamics:

```sh
.lake/build/bin/lean-batfish-sim exports <export-dir> <prefix>
.lake/build/bin/lean-batfish-sim forward <export-dir> <ip>
```

See which exported snapshots are inside the modeled subset, and why the others are not:

```sh
.venv/bin/python tools/scan.py --verbose
```
