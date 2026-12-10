"""Generate the Cisco IOS configurations of a k-pod fat tree whose routing is decided by
communities alone, from a random assignment of links to tenants.

    python3 experiments/tolerance/generate.py K [--assignment NAME] [OUT]
    python3 experiments/tolerance/generate.py --all
    python3 experiments/tolerance/generate.py --answers

writes `OUT/configs/<host>.cfg` (default `OUT`: `experiments/tolerance/spec/<NAME>/k<K>`), one
file per router. `--all` writes every network of the experiment; `--answers` prints the fault
tolerance of each (see `tolerance` below) and writes `answers.json` next to this script.

**Topology.** Al-Fares et al.'s fat tree, with the routers named as in the CB-Ver benchmarks:
`(k/2)^2` cores `core<c>`, and in each pod `p < k` the aggregation routers `aggr<p>_<i>` and
the edge (top-of-rack) routers `edge<p>_<x>`, `i, x < k/2`. Every aggregation router of a pod
is linked to every edge router of the pod; core `c` is linked to the aggregation router
`c / (k/2)` of every pod. Routing is eBGP only, every router in its own AS (RFC 7938), one
session per link. Every router announces its loopback, and every edge router its server
subnet.

**The assignment.** Every edge router hosts the servers of one of `TENANTS` tenants, and every
link is *closed* to some of the tenants: it carries no route of theirs, in either direction.
Both are drawn at random (`assign`): the tenant of each edge router uniformly, and each link is
closed to each tenant independently with the assignment's probability. So for every pair of
edge routers, the assignment says which links a route from one to the other may take: those
that are open to the tenant of the router that announces it.

**The policy** enforces the assignment with communities only; no route map matches a prefix or
an AS path.

* An edge router tags what it announces with its tenant's community, `65100:<t>`.
* A router refuses, from each neighbor, the routes of the tenants the link is closed to: one
  route map per neighbor, with one `deny` clause per closed tenant.
* A route is tagged `65000:1` when it goes down a link (core to aggregation, aggregation to
  edge) and is never sent or accepted up again, so paths are valley-free.
* An aggregation router prefers the routes of its own edge routers (local preference 200) to
  those from cores (100).

The comments written into the configurations describe each route map.
"""

import argparse
import json
import random
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent

DOWN = "65000:1"          # the route has gone down a link (core -> aggr, aggr -> edge)
TENANT = "65100:{t}"      # the route was announced by an edge router of tenant t
TENANTS = 4

# The assignments: the probability that a link is closed to a tenant.
ASSIGNMENTS = {"light": 0.1, "heavy": 0.2}
SIZES = (4, 12, 20)
# The destination of the properties: the server subnet of this router.
ORIGIN = "edge0_0"


def asn(role, p=0, i=0):
    """Private 4-byte ASes: 42000PP1II for aggregation and 42000PP2XX for edge routers of
    pod PP, 4200100CCC for cores."""
    if role == "core":
        return 4200100000 + i
    return 4200000000 + 1000 * p + (100 if role == "aggr" else 200) + i


def topology(k):
    """The routers, in the order that numbers their loopbacks, and the links, in the order
    that numbers their addresses: (upper router, lower router)."""
    h = k // 2
    hosts = [f"core{c}" for c in range(h * h)]
    for p in range(k):
        hosts += [f"aggr{p}_{i}" for i in range(h)]
        hosts += [f"edge{p}_{x}" for x in range(h)]
    links = []
    for p in range(k):
        for i in range(h):
            for c in range(i * h, (i + 1) * h):
                links.append((f"core{c}", f"aggr{p}_{i}"))
    for p in range(k):
        for i in range(h):
            for x in range(h):
                links.append((f"aggr{p}_{i}", f"edge{p}_{x}"))
    return hosts, links


def role(host):
    """(tier, pod, index) of a router; a core has no pod."""
    if host.startswith("core"):
        return ("core", None, int(host[4:]))
    p, i = host[4:].split("_")
    return (host[:4], int(p), int(i))


def assign(k, name, seed):
    """The assignment `name` of the fat tree with `k` pods, drawn with `seed`: the tenant of
    each edge router, and the tenants each link is closed to."""
    rng = random.Random(f"tolerance-{k}-{name}-{seed}")
    hosts, links = topology(k)
    tenant = {h: rng.randint(1, TENANTS) for h in hosts if h.startswith("edge")}
    q = ASSIGNMENTS[name]
    closed = {l: sorted(t for t in range(1, TENANTS + 1) if rng.random() < q) for l in links}
    return tenant, closed


def route_graph(k, tenant, closed):
    """The links a route of `ORIGIN`'s subnet may take, each in the direction it takes it: up
    from `ORIGIN` to the aggregation routers of its pod and from them to the cores, and down
    everywhere else. Only the links open to `ORIGIN`'s tenant."""
    t0 = tenant[ORIGIN]
    pod0 = role(ORIGIN)[1]
    edges = []
    for (up, low), ts in closed.items():
        if t0 in ts:
            continue
        if low == ORIGIN or (up.startswith("core") and role(low)[1] == pod0):
            edges.append((low, up))
        else:
            edges.append((up, low))
    return edges


def max_flow(edges, source, target):
    """The largest number of link-disjoint paths from `source` to `target` along `edges`, and
    a smallest set of links whose removal disconnects them (Ford and Fulkerson)."""
    adj = {}
    flow = {e: 0 for e in edges}
    for e in edges:
        adj.setdefault(e[0], []).append((e[1], e, 1))
        adj.setdefault(e[1], []).append((e[0], e, -1))
    value = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and target not in parent:
            u = queue.popleft()
            for v, e, d in adj.get(u, []):
                if v not in parent and flow[e] == (0 if d == 1 else 1):
                    parent[v] = (u, e, d)
                    queue.append(v)
        if target not in parent:
            break
        v = target
        while parent[v]:
            u, e, d = parent[v]
            flow[e] += d
            v = u
        value += 1
    cut = [e for e in edges if e[0] in parent and e[1] not in parent]
    return value, cut


def tolerance(k, tenant, closed):
    """The fault tolerance of "every edge router has a route to `ORIGIN`'s subnet": the
    largest number of links that may fail without any edge router losing every path, which is
    one less than the smallest number of link-disjoint paths to an edge router (Menger). Also
    an edge router with that few paths and a smallest set of links that cuts it off. -1 if
    some edge router has no path at all."""
    edges = route_graph(k, tenant, closed)
    best = None
    for host in tenant:
        if host == ORIGIN:
            continue
        value, cut = max_flow(edges, ORIGIN, host)
        if best is None or value < best[0]:
            best = (value, host, cut)
    return best[0] - 1, best[1], best[2]


def seed_of(k, name):
    """The seed of the experiment's network: the first for which the network tolerates at
    least two failed links (one at 4 pods, where no fat tree tolerates more), so that its
    fault tolerance is not a matter of reachability alone."""
    least = min(2, k // 2 - 1)
    seed = 1
    while tolerance(k, *assign(k, name, seed))[0] < least:
        seed += 1
    return seed


def addresses(k):
    """Loopbacks in 172.16.0.0/16, server subnets 10.<pod>.<x>.0/24, links /31s from
    100.64.0.0/16. Gives the loopback of each router and its interfaces,
    host -> [(address, neighbor, the neighbor's address)]."""
    hosts, links = topology(k)
    loopback = {h: f"172.16.{n >> 8}.{n & 255}" for n, h in enumerate(hosts)}
    iface = {h: [] for h in hosts}
    for n, (a, b) in enumerate(links):
        base = 2 * n
        ipa = f"100.64.{base >> 8}.{base & 255}"
        ipb = f"100.64.{(base + 1) >> 8}.{(base + 1) & 255}"
        iface[a].append((ipa, b, ipb))
        iface[b].append((ipb, a, ipa))
    return loopback, iface


def closed_to(closed, a, b):
    """The tenants the link between `a` and `b` is closed to."""
    return closed[(a, b)] if (a, b) in closed else closed[(b, a)]


def config(host, k, tenant, closed, loopback, iface):
    tier, p, idx = role(host)
    out = ["!", "version 15.2", "!", f"hostname {host}", "!",
           "interface Loopback0", f" ip address {loopback[host]} 255.255.255.255", "!"]
    for n, (ip, nbr, _) in enumerate(iface[host]):
        out += [f"interface GigabitEthernet0/{n}", f" description to {nbr}",
                f" ip address {ip} 255.255.255.254", " no shutdown", "!"]
    if tier == "edge":
        out += ["interface GigabitEthernet1/0", f" description servers of tenant {tenant[host]}",
                f" ip address 10.{p}.{idx}.1 255.255.255.0", " no shutdown", "!"]
    out += [f"router bgp {asn(tier, p or 0, idx)}", f" bgp router-id {loopback[host]}",
            " bgp log-neighbor-changes",
            f" network {loopback[host]} mask 255.255.255.255"]
    if tier == "edge":
        out.append(f" network 10.{p}.{idx}.0 mask 255.255.255.0")
    for ip, nbr, nip in iface[host]:
        ntier, np_, nidx = role(nbr)
        if tier == "core" or tier == "edge":
            rout = "TO-AGGR"
        else:
            rout = "TO-CORE" if ntier == "core" else "TO-EDGE"
        out += [f" neighbor {nip} remote-as {asn(ntier, np_ or 0, nidx)}",
                f" neighbor {nip} description {nbr}",
                f" neighbor {nip} send-community",
                f" neighbor {nip} route-map FROM-{nbr.upper()} in",
                f" neighbor {nip} route-map {rout} out"]
    out.append("!")

    out += [f"ip community-list standard DOWN permit {DOWN}"]
    out += [f"ip community-list standard TENANT-{t} permit {TENANT.format(t=t)}"
            for t in range(1, TENANTS + 1)]
    out.append("!")

    # What is announced.
    if tier == "edge":
        out += ["! An edge router announces only its own prefixes, tagged with its tenant:",
                "! everything it learns has gone down a link.",
                "route-map TO-AGGR deny 10", " match community DOWN",
                "route-map TO-AGGR permit 20",
                f" set community {TENANT.format(t=tenant[host])} additive", "!"]
    elif tier == "aggr":
        out += ["! Routes sent down are tagged as such.",
                "route-map TO-EDGE permit 10", f" set community {DOWN} additive", "!",
                "! A route that has gone down a link is never sent up again.",
                "route-map TO-CORE deny 10", " match community DOWN",
                "route-map TO-CORE permit 20", "!"]
    else:
        out += ["! Routes sent down are tagged as such.",
                "route-map TO-AGGR permit 10", f" set community {DOWN} additive", "!"]

    # What is accepted, neighbor by neighbor.
    for _, nbr, _ in iface[host]:
        ntier = role(nbr)[0]
        ts = closed_to(closed, host, nbr)
        name = f"FROM-{nbr.upper()}"
        below = (tier == "core") or (tier == "aggr" and ntier == "edge")
        if ts:
            what = ", ".join(str(t) for t in ts)
            out.append(f"! The link to {nbr} is closed to tenant{'s' if len(ts) > 1 else ''} "
                       f"{what}.")
        else:
            out.append(f"! The link to {nbr} is open to every tenant.")
        seq = 10
        if below:
            out += [f"route-map {name} deny {seq}", " match community DOWN"]
            seq += 10
        for t in ts:
            out += [f"route-map {name} deny {seq}", f" match community TENANT-{t}"]
            seq += 10
        out.append(f"route-map {name} permit {seq}")
        if tier == "aggr":
            out.append(f" set local-preference {200 if ntier == 'edge' else 100}")
        out.append("!")
    out += ["end", ""]
    return "\n".join(out)


def write(k, name, out=None):
    seed = seed_of(k, name)
    tenant, closed = assign(k, name, seed)
    out = out or HERE / "spec" / name / f"k{k}"
    cfgs = out / "configs"
    cfgs.mkdir(parents=True, exist_ok=True)
    for f in cfgs.glob("*.cfg"):
        f.unlink()
    hosts, links = topology(k)
    loopback, iface = addresses(k)
    for host in hosts:
        (cfgs / f"{host}.cfg").write_text(config(host, k, tenant, closed, loopback, iface))
    print(f"{name}, k={k}, seed {seed}: {len(hosts)} routers, {len(links)} links, "
          f"written to {cfgs}")


def answers():
    """The fault tolerance of every network of the experiment, with a witness of its bound."""
    out = {}
    for name in ASSIGNMENTS:
        for k in SIZES:
            seed = seed_of(k, name)
            tenant, closed = assign(k, name, seed)
            value, host, cut = tolerance(k, tenant, closed)
            out[f"{name}/k{k}"] = {
                "seed": seed, "tenant": tenant[ORIGIN], "tolerance": value,
                "cut_off": host, "cut": [list(e) for e in cut],
                "closed_links": sum(1 for ts in closed.values() if tenant[ORIGIN] in ts),
                "links": len(closed)}
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("k", type=int, nargs="?")
    ap.add_argument("out", nargs="?", type=Path)
    ap.add_argument("--assignment", choices=sorted(ASSIGNMENTS), default="light")
    ap.add_argument("--all", action="store_true", help="every network of the experiment")
    ap.add_argument("--answers", action="store_true",
                    help="print each network's fault tolerance and write answers.json")
    args = ap.parse_args()
    if args.answers:
        ans = answers()
        (HERE / "answers.json").write_text(json.dumps(ans, indent=1) + "\n")
        for key, a in ans.items():
            print(f"{key}: seed {a['seed']}, tenant {a['tenant']}, {a['closed_links']} of "
                  f"{a['links']} links closed to it, tolerance {a['tolerance']} "
                  f"({a['cut_off']} is cut off by {len(a['cut'])} links)")
        return
    if args.all:
        for name in ASSIGNMENTS:
            for k in SIZES:
                write(k, name)
        return
    k = args.k
    # The k^3 / 2 links take k^3 addresses from 100.64.0.0/16, so k is at most 40.
    assert k is not None and k % 2 == 0 and 4 <= k <= 40, "k must be even, between 4 and 40"
    write(k, args.assignment, args.out)


if __name__ == "__main__":
    main()
