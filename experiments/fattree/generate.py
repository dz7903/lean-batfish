"""Generate the Cisco IOS configurations of a k-pod fat tree.

    python3 experiments/fattree/generate.py K [OUT]

writes `OUT/configs/<host>.cfg` (default `OUT`: `experiments/fattree/spec/k<K>`), one file
per router. The topology is Al-Fares et al.'s fat tree, with the routers named as in the
CB-Ver benchmarks: `(k/2)^2` cores `core<c>`, and in each pod `p < k` the aggregation routers
`aggr<p>_<i>` and the edge (top-of-rack) routers `edge<p>_<x>`, `i, x < k/2`. Every
aggregation router of a pod is linked to every edge router of the pod; core `c` is linked to
the aggregation router `c / (k/2)` of every pod.

Routing is eBGP only, every router in its own AS (RFC 7938). The policies are described in
`experiments/fattree/plan.md` and in the comments written into the configurations.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Communities, all in the fabric's namespace 65000-65002.
DOWN = "65000:1"          # the route has gone down a link (core -> aggr, aggr -> edge)
POD = "65001:{p}"         # the route was originated in pod p
SERVERS = "65002:1"       # a server subnet
INFRA = "65002:2"         # a router loopback


def asn(role, p=0, i=0):
    """Private 4-byte ASes: 42000PP1II for aggregation and 42000PP2XX for edge routers of
    pod PP, 4200100CCC for cores."""
    if role == "core":
        return 4200100000 + i
    return 4200000000 + 1000 * p + (100 if role == "aggr" else 200) + i


def pod_as_regex(p):
    return "_42000%02d[12][0-9][0-9]_" % p


def build(k):
    h = k // 2
    nodes = {}  # host -> dict(role, pod, idx, asn, nbrs=[host])
    order = []

    def add(host, role, p, i):
        nodes[host] = dict(role=role, pod=p, idx=i, asn=asn(role, p, i), nbrs=[])
        order.append(host)

    for c in range(h * h):
        add(f"core{c}", "core", None, c)
    for p in range(k):
        for i in range(h):
            add(f"aggr{p}_{i}", "aggr", p, i)
        for x in range(h):
            add(f"edge{p}_{x}", "edge", p, x)

    links = []
    for p in range(k):
        for i in range(h):
            for c in range(i * h, (i + 1) * h):
                links.append((f"core{c}", f"aggr{p}_{i}"))
    for p in range(k):
        for i in range(h):
            for x in range(h):
                links.append((f"aggr{p}_{i}", f"edge{p}_{x}"))

    # Addresses: loopbacks in 172.16.0.0/16, server subnets 10.<pod>.<x>.0/24, links /31s
    # from 100.64.0.0/16.
    for n, host in enumerate(order):
        nodes[host]["loopback"] = f"172.16.{n >> 8}.{n & 255}"
    iface = {host: [] for host in order}  # host -> [(ifname, ip, nbr, nbr_ip)]
    for l, (a, b) in enumerate(links):
        base = 2 * l
        ipa = f"100.64.{base >> 8}.{base & 255}"
        ipb = f"100.64.{(base + 1) >> 8}.{(base + 1) & 255}"
        iface[a].append((ipa, b, ipb))
        iface[b].append((ipb, a, ipa))
        nodes[a]["nbrs"].append(b)
        nodes[b]["nbrs"].append(a)
    return nodes, order, iface


def drained(k):
    """The aggregation router being drained for maintenance: it prepends its AS three times
    to everything it announces, so that its neighbors prefer other paths."""
    return "aggr0_1"


BOGONS = [
    "ip prefix-list BOGONS seq 5 permit 0.0.0.0/0",
    "ip prefix-list BOGONS seq 10 permit 0.0.0.0/8 le 32",
    "ip prefix-list BOGONS seq 15 permit 127.0.0.0/8 le 32",
    "ip prefix-list BOGONS seq 20 permit 169.254.0.0/16 le 32",
    "ip prefix-list BOGONS seq 25 permit 224.0.0.0/3 le 32",
]
FABRIC = [
    "ip prefix-list FABRIC seq 5 permit 10.0.0.0/8 ge 24 le 24",
    "ip prefix-list FABRIC seq 10 permit 172.16.0.0/16 ge 32",
]


def config(host, k, nodes, iface):
    nd = nodes[host]
    role, p = nd["role"], nd["pod"]
    out = ["!", "version 15.2", "!", f"hostname {host}", "!",
           "interface Loopback0", f" ip address {nd['loopback']} 255.255.255.255", "!"]
    for n, (ip, nbr, _) in enumerate(iface[host]):
        out += [f"interface GigabitEthernet0/{n}", f" description to {nbr}",
                f" ip address {ip} 255.255.255.254", " no shutdown", "!"]
    if role == "edge":
        out += ["interface GigabitEthernet1/0", " description servers",
                f" ip address 10.{p}.{nd['idx']}.1 255.255.255.0", " no shutdown", "!"]

    prepend = " ".join([str(nd["asn"])] * 3) if host == drained(k) else None

    out += [f"router bgp {nd['asn']}", f" bgp router-id {nd['loopback']}",
            " bgp log-neighbor-changes",
            f" network {nd['loopback']} mask 255.255.255.255"]
    if role == "edge":
        out.append(f" network 10.{p}.{nd['idx']}.0 mask 255.255.255.0")
    for ip, nbr, nip in iface[host]:
        nn = nodes[nbr]
        if role == "core":
            rin, rout = "FROM-AGGR", "TO-AGGR"
        elif role == "edge":
            rin, rout = "FROM-AGGR", "TO-AGGR"
        elif nn["role"] == "core":
            rin, rout = "FROM-CORE", "TO-CORE"
        else:
            rin, rout = f"FROM-{nbr.upper()}", "TO-EDGE"
        out += [f" neighbor {nip} remote-as {nn['asn']}",
                f" neighbor {nip} description {nbr}",
                f" neighbor {nip} send-community",
                f" neighbor {nip} route-map {rin} in",
                f" neighbor {nip} route-map {rout} out"]
    out.append("!")

    out += [f"ip community-list standard DOWN permit {DOWN}", "!"] + BOGONS + ["!"]
    if role == "edge":
        x = nd["idx"]
        out += [f"ip prefix-list OWN seq 5 permit 10.{p}.{x}.0/24",
                f"ip prefix-list OWN seq 10 permit {nd['loopback']}/32", "!",
                "! Edge routers announce only their own server subnet and loopback, tagged",
                "! with their pod and the kind of prefix, and never pass on what they learn.",
                "route-map TO-AGGR permit 10",
                f" match ip address prefix-list OWN-SERVERS",
                f" set community {POD.format(p=p)} {SERVERS} additive",
                "route-map TO-AGGR permit 20",
                f" match ip address prefix-list OWN-LOOPBACK",
                f" set community {POD.format(p=p)} {INFRA} additive",
                "route-map TO-AGGR deny 30", "!",
                f"ip prefix-list OWN-SERVERS seq 5 permit 10.{p}.{x}.0/24",
                f"ip prefix-list OWN-LOOPBACK seq 5 permit {nd['loopback']}/32", "!",
                "route-map FROM-AGGR deny 10", " match ip address prefix-list BOGONS",
                "route-map FROM-AGGR deny 20", " match ip address prefix-list OWN",
                "route-map FROM-AGGR permit 30", " set local-preference 100", "!"]
    elif role == "aggr":
        out += [f"ip as-path access-list POD permit {pod_as_regex(p)}", "!"]
        for nbr in nd["nbrs"]:
            nn = nodes[nbr]
            if nn["role"] != "edge":
                continue
            x = nn["idx"]
            out += [f"ip prefix-list TOR-{x} seq 5 permit 10.{p}.{x}.0/24",
                    f"ip prefix-list TOR-{x} seq 10 permit {nn['loopback']}/32", "!",
                    f"! Accept from {nbr} only its own prefixes, never a route that went down,",
                    "! and prefer routes from below.",
                    f"route-map FROM-{nbr.upper()} deny 10", " match community DOWN",
                    f"route-map FROM-{nbr.upper()} permit 20",
                    f" match ip address prefix-list TOR-{x}",
                    " set local-preference 200",
                    f"route-map FROM-{nbr.upper()} deny 30", "!"]
        to_edge = ["! Routes sent down are tagged as such.",
                   "route-map TO-EDGE permit 10", f" set community {DOWN} additive"]
        to_core = ["! A route that has gone down a link is never sent up again.",
                   "route-map TO-CORE deny 10", " match community DOWN",
                   "route-map TO-CORE permit 20"]
        if prepend:
            to_edge.append(f" set as-path prepend {prepend}")
            to_core.append(f" set as-path prepend {prepend}")
            out += ["! This router is being drained for maintenance: it lengthens the AS path",
                    "! of everything it announces.", "!"]
        out += ["! Refuse routes from cores that have already passed through this pod.",
                "route-map FROM-CORE deny 10", " match as-path POD",
                "route-map FROM-CORE deny 20", " match ip address prefix-list BOGONS",
                "route-map FROM-CORE permit 30", " set local-preference 100", "!"]
        out += to_edge + ["!"] + to_core + ["!"]
    else:
        out += FABRIC + ["!",
                "! Accept only fabric prefixes, and never a route that has gone down a link.",
                "route-map FROM-AGGR deny 10", " match community DOWN",
                "route-map FROM-AGGR deny 20", " match ip address prefix-list BOGONS",
                "route-map FROM-AGGR permit 30", " match ip address prefix-list FABRIC",
                "route-map FROM-AGGR deny 40", "!",
                "! Routes sent down are tagged as such.",
                "route-map TO-AGGR permit 10", f" set community {DOWN} additive", "!"]
    out += ["end", ""]
    return "\n".join(out)


def main():
    k = int(sys.argv[1])
    # The k^3 / 2 links take k^3 addresses from 100.64.0.0/16, so k is at most 40.
    assert k % 2 == 0 and 4 <= k <= 40, "k must be even, between 4 and 40"
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE / "spec" / f"k{k}"
    cfgs = out / "configs"
    cfgs.mkdir(parents=True, exist_ok=True)
    for f in cfgs.glob("*.cfg"):
        f.unlink()
    nodes, order, iface = build(k)
    for host in order:
        (cfgs / f"{host}.cfg").write_text(config(host, k, nodes, iface))
    nlinks = sum(len(v) for v in iface.values()) // 2
    print(f"k={k}: {len(order)} routers, {nlinks} links, written to {cfgs}")


if __name__ == "__main__":
    main()
