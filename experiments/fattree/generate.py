"""Generate the Cisco IOS configurations of a k-pod fat tree, under one of four policies.

    python3 experiments/fattree/generate.py K [--policy POLICY] [OUT]

writes `OUT/configs/<host>.cfg` (default `OUT`: `experiments/fattree/spec/<POLICY>/k<K>`), one
file per router. The topology is Al-Fares et al.'s fat tree, with the routers named as in the
CB-Ver benchmarks: `(k/2)^2` cores `core<c>`, and in each pod `p < k` the aggregation routers
`aggr<p>_<i>` and the edge (top-of-rack) routers `edge<p>_<x>`, `i, x < k/2`. Every
aggregation router of a pod is linked to every edge router of the pod; core `c` is linked to
the aggregation router `c / (k/2)` of every pod.

Routing is eBGP only, every router in its own AS (RFC 7938), one session per link. Every
router announces its loopback, and every edge router its server subnet. The policies
(`POLICIES`, default `guarded`):

* `plain`: no routing policy at all. Routers pass on whatever they select, unchanged.
* `guarded`: the fabric enforces valley-free routing. Routes are tagged when they go down a
  link and are never sent up again, routers accept only what their neighbors should send, and
  one aggregation router (`aggr0_1`) is drained: it prepends its AS three times.
* `open`: `guarded`, and every core has a BGP neighbor outside the snapshot (a WAN router in
  AS 64500). Cores refuse the fabric's own prefixes and AS numbers from the WAN, tag what they
  accept, and announce only server subnets to it.
* `irregular`: `guarded` without its symmetry. Some pods keep legacy 2-byte AS numbers, several
  aggregation routers are drained by different amounts, some edge routers prefer one
  aggregation router, some cores set a MED, some pods add a community of their own, and a few
  links between cores and aggregation routers are absent.

The comments written into the configurations describe each route map.
"""


import argparse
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


POLICIES = ("plain", "guarded", "open", "irregular")

WAN_AS = 64500
EXTERNAL = "65003:1"      # the route was learned from the WAN


def legacy(policy, p):
    """Whether pod `p` keeps legacy 2-byte AS numbers (policy `irregular`): pods 1, 6, 11, 16."""
    return policy == "irregular" and p is not None and p % 5 == 1


def asn_of(policy, role, p, i):
    """The AS of a router. Legacy pod `p` uses 646xx, 647xx, ...: aggregation routers
    `64600 + 100 (p / 5) + i`, edge routers 50 more."""
    if legacy(policy, p):
        return 64600 + 100 * (p // 5) + (0 if role == "aggr" else 50) + i
    return asn(role, p or 0, i)


def pod_regex(policy, p):
    """The AS-path regex of the ASes of pod `p`."""
    if legacy(policy, p):
        return "_64%d[0-9][0-9]_" % (6 + p // 5)
    return pod_as_regex(p)


def prepends(policy, host, nd):
    """How many times a drained aggregation router prepends its AS to what it announces.
    `aggr0_1` is drained in every policy but `plain`; `irregular` also drains the first
    aggregation router of pods 2, 5, 8, ..., by one or two."""
    if policy == "plain" or nd["role"] != "aggr":
        return 0
    if host == "aggr0_1":
        return 3
    if policy == "irregular" and nd["pod"] % 3 == 2 and nd["idx"] == 0:
        return 1 + nd["pod"] % 2
    return 0


def absent(policy, c, p):
    """Whether the link between core `c` and pod `p` is absent (policy `irregular`). Pod 0
    keeps all its links, and of any 23 cores in a row a pod misses at most one."""
    return policy == "irregular" and p != 0 and (c + 2 * p) % 23 == 3


def prefers_first(policy, nd):
    """Whether an edge router prefers its pod's first aggregation router (`irregular`)."""
    return policy == "irregular" and nd["role"] == "edge" and (nd["pod"] + nd["idx"]) % 4 == 3


def sets_med(policy, nd):
    """Whether a core sets a MED on what it sends down (`irregular`)."""
    return policy == "irregular" and nd["role"] == "core" and nd["idx"] % 3 == 1


def pod_tag(policy, nd):
    """The community a pod's aggregation routers add to what they send down (`irregular`)."""
    if policy == "irregular" and nd["role"] == "aggr" and nd["pod"] % 5 == 2:
        return "65010:%d" % nd["pod"]
    return None


def build(k, policy="guarded"):
    h = k // 2
    nodes = {}  # host -> dict(role, pod, idx, asn, nbrs=[host])
    order = []

    def add(host, role, p, i):
        nodes[host] = dict(role=role, pod=p, idx=i, asn=asn_of(policy, role, p, i), nbrs=[])
        order.append(host)

    for c in range(h * h):
        add(f"core{c}", "core", None, c)
    for p in range(k):
        for i in range(h):
            add(f"aggr{p}_{i}", "aggr", p, i)
        for x in range(h):
            add(f"edge{p}_{x}", "edge", p, x)

    # The links, in the order that numbers their addresses. An absent link keeps its
    # addresses unused, so the other links have the same addresses under every policy.
    links = []
    for p in range(k):
        for i in range(h):
            for c in range(i * h, (i + 1) * h):
                links.append((f"core{c}", f"aggr{p}_{i}", absent(policy, c, p)))
    for p in range(k):
        for i in range(h):
            for x in range(h):
                links.append((f"aggr{p}_{i}", f"edge{p}_{x}", False))

    # Addresses: loopbacks in 172.16.0.0/16, server subnets 10.<pod>.<x>.0/24, links /31s
    # from 100.64.0.0/16, WAN links /31s from 198.18.0.0/16.
    for n, host in enumerate(order):
        nodes[host]["loopback"] = f"172.16.{n >> 8}.{n & 255}"
    iface = {host: [] for host in order}  # host -> [(ip, nbr, nbr_ip)]
    for l, (a, b, gone) in enumerate(links):
        if gone:
            continue
        base = 2 * l
        ipa = f"100.64.{base >> 8}.{base & 255}"
        ipb = f"100.64.{(base + 1) >> 8}.{(base + 1) & 255}"
        iface[a].append((ipa, b, ipb))
        iface[b].append((ipb, a, ipa))
        nodes[a]["nbrs"].append(b)
        nodes[b]["nbrs"].append(a)
    return nodes, order, iface


def wan_addresses(c):
    """The core's and the WAN router's addresses on the WAN link of core `c`."""
    base = 2 * c
    return (f"198.18.{base >> 8}.{base & 255}", f"198.18.{(base + 1) >> 8}.{(base + 1) & 255}")


def bogons(policy):
    out = [] if policy == "open" else ["ip prefix-list BOGONS seq 5 permit 0.0.0.0/0"]
    return out + [
        "ip prefix-list BOGONS seq 10 permit 0.0.0.0/8 le 32",
        "ip prefix-list BOGONS seq 15 permit 127.0.0.0/8 le 32",
        "ip prefix-list BOGONS seq 20 permit 169.254.0.0/16 le 32",
        "ip prefix-list BOGONS seq 25 permit 224.0.0.0/3 le 32",
    ]


FABRIC = [
    "ip prefix-list FABRIC seq 5 permit 10.0.0.0/8 ge 24 le 24",
    "ip prefix-list FABRIC seq 10 permit 172.16.0.0/16 ge 32",
]


def header(host, nd, iface, policy):
    role, p = nd["role"], nd["pod"]
    out = ["!", "version 15.2", "!", f"hostname {host}", "!",
           "interface Loopback0", f" ip address {nd['loopback']} 255.255.255.255", "!"]
    for n, (ip, nbr, _) in enumerate(iface[host]):
        out += [f"interface GigabitEthernet0/{n}", f" description to {nbr}",
                f" ip address {ip} 255.255.255.254", " no shutdown", "!"]
    if role == "edge":
        out += ["interface GigabitEthernet1/0", " description servers",
                f" ip address 10.{p}.{nd['idx']}.1 255.255.255.0", " no shutdown", "!"]
    if role == "core" and policy == "open":
        out += ["interface GigabitEthernet2/0", " description to the WAN",
                f" ip address {wan_addresses(nd['idx'])[0]} 255.255.255.254", " no shutdown", "!"]
    out += [f"router bgp {nd['asn']}", f" bgp router-id {nd['loopback']}",
            " bgp log-neighbor-changes",
            f" network {nd['loopback']} mask 255.255.255.255"]
    if role == "edge":
        out.append(f" network 10.{p}.{nd['idx']}.0 mask 255.255.255.0")
    return out


def config_plain(host, k, nodes, iface):
    nd = nodes[host]
    out = header(host, nd, iface, "plain")
    for ip, nbr, nip in iface[host]:
        out += [f" neighbor {nip} remote-as {nodes[nbr]['asn']}",
                f" neighbor {nip} description {nbr}"]
    out += ["!", "end", ""]
    return "\n".join(out)


def config(host, k, nodes, iface, policy="guarded"):
    if policy == "plain":
        return config_plain(host, k, nodes, iface)
    nd = nodes[host]
    role, p = nd["role"], nd["pod"]
    out = header(host, nd, iface, policy)
    n_prepend = prepends(policy, host, nd)
    prepend = " ".join([str(nd["asn"])] * n_prepend) if n_prepend else None
    preferred = f"aggr{p}_0" if prefers_first(policy, nd) else None

    for ip, nbr, nip in iface[host]:
        nn = nodes[nbr]
        if role == "core":
            rin, rout = "FROM-AGGR", "TO-AGGR"
        elif role == "edge":
            rin, rout = ("FROM-AGGR-PREFERRED" if nbr == preferred else "FROM-AGGR"), "TO-AGGR"
        elif nn["role"] == "core":
            rin, rout = "FROM-CORE", "TO-CORE"
        else:
            rin, rout = f"FROM-{nbr.upper()}", "TO-EDGE"
        out += [f" neighbor {nip} remote-as {nn['asn']}",
                f" neighbor {nip} description {nbr}",
                f" neighbor {nip} send-community",
                f" neighbor {nip} route-map {rin} in",
                f" neighbor {nip} route-map {rout} out"]
    if role == "core" and policy == "open":
        wan = wan_addresses(nd["idx"])[1]
        out += [f" neighbor {wan} remote-as {WAN_AS}",
                f" neighbor {wan} description WAN",
                f" neighbor {wan} route-map FROM-WAN in",
                f" neighbor {wan} route-map TO-WAN out"]
    out.append("!")

    out += [f"ip community-list standard DOWN permit {DOWN}", "!"] + bogons(policy) + ["!"]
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
        if preferred:
            out += [f"! This router prefers what {preferred} sends.",
                    "route-map FROM-AGGR-PREFERRED deny 10", " match ip address prefix-list BOGONS",
                    "route-map FROM-AGGR-PREFERRED deny 20", " match ip address prefix-list OWN",
                    "route-map FROM-AGGR-PREFERRED permit 30", " set local-preference 150", "!"]
    elif role == "aggr":
        out += [f"ip as-path access-list POD permit {pod_regex(policy, p)}", "!"]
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
        tag = pod_tag(policy, nd)
        if tag:
            to_edge[1:1] = ["! This pod also marks them with a community of its own."]
            to_edge[-1] = f" set community {DOWN} {tag} additive"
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
                "route-map TO-AGGR permit 10", f" set community {DOWN} additive"]
        if sets_med(policy, nd):
            out += [" set metric 50"]
        out += ["!"]
        if policy == "open":
            out += ["ip prefix-list INTERNAL seq 5 permit 10.0.0.0/8 le 32",
                    "ip prefix-list INTERNAL seq 10 permit 172.16.0.0/12 le 32",
                    "ip prefix-list INTERNAL seq 15 permit 100.64.0.0/10 le 32",
                    "ip prefix-list INTERNAL seq 20 permit 198.18.0.0/15 le 32",
                    "ip prefix-list SERVERS seq 5 permit 10.0.0.0/8 ge 24 le 24",
                    "ip as-path access-list FABRIC-AS permit _42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]_",
                    f"ip community-list standard EXTERNAL permit {EXTERNAL}", "!",
                    "! From the WAN: never the fabric's own prefixes or AS numbers. What is",
                    "! accepted loses the communities it came with, is marked as external, and",
                    "! is less preferred than anything from inside.",
                    "route-map FROM-WAN deny 10", " match ip address prefix-list INTERNAL",
                    "route-map FROM-WAN deny 20", " match ip address prefix-list BOGONS",
                    "route-map FROM-WAN deny 30", " match as-path FABRIC-AS",
                    "route-map FROM-WAN permit 40", f" set community {EXTERNAL}",
                    " set local-preference 80", "!",
                    "! To the WAN: the server subnets only, and nothing learned from the WAN.",
                    "route-map TO-WAN deny 10", " match community EXTERNAL",
                    "route-map TO-WAN permit 20", " match ip address prefix-list SERVERS",
                    "route-map TO-WAN deny 30", "!"]
    out += ["end", ""]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("k", type=int)
    ap.add_argument("out", nargs="?", type=Path)
    ap.add_argument("--policy", choices=POLICIES, default="guarded")
    args = ap.parse_args()
    k, policy = args.k, args.policy
    # The k^3 / 2 links take k^3 addresses from 100.64.0.0/16, so k is at most 40.
    assert k % 2 == 0 and 4 <= k <= 40, "k must be even, between 4 and 40"
    out = args.out or HERE / "spec" / policy / f"k{k}"
    cfgs = out / "configs"
    cfgs.mkdir(parents=True, exist_ok=True)
    for f in cfgs.glob("*.cfg"):
        f.unlink()
    nodes, order, iface = build(k, policy)
    for host in order:
        (cfgs / f"{host}.cfg").write_text(config(host, k, nodes, iface, policy))
    nlinks = sum(len(v) for v in iface.values()) // 2
    print(f"{policy}, k={k}: {len(order)} routers, {nlinks} links, written to {cfgs}")


if __name__ == "__main__":
    main()
