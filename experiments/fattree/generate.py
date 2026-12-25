"""Generate the Cisco IOS configurations of fat trees whose links are closed to some tenants.

    python3 experiments/fattree/generate.py tenants 4 20 40
    python3 experiments/fattree/generate.py exits 4 20 40
    python3 experiments/fattree/generate.py --facts tenants 4 20 40

writes `spec/<network>/k<K>/configs/<host>.cfg`, one file per router. `--facts` prints what the
assignment implies (never given to an agent).

**Topology.** Al-Fares et al.'s fat tree: `(k/2)^2` cores `core<c>`, and in each pod `p < k` the
aggregation routers `aggr<p>_<i>` and the edge routers `edge<p>_<x>`, `i, x < k/2`. Every
aggregation router of a pod is linked to every edge router of the pod; core `c` is linked to
the aggregation router `c / (k/2)` of every pod. eBGP only, every router in its own AS, one
session per link.

**Tenants.** There are `TENANTS` tenants. An edge router's servers belong to one or two of them,
and what it announces carries their communities `65100:<t>`. A link may be *closed* to one or two
tenants (its zone): a route that carries the community of one of them does not cross it, in
either direction. So which links a route may use depends on the communities it carries.

**Three generations of configurations.** The same intent is written in three ways, and every
router has one of them at random (`STYLES`): `deny` (the receiver refuses the closed tenants,
one clause each), `block` (the receiver refuses one community list), `sender` (the router does
not send what the link is closed to; its receivers do not check again; not for edge routers,
which tag their routes as they send them). They also differ in
preferences and in the attributes they set on the way.

**`exits`** is `tenants` with a BGP neighbor outside the network (a WAN router, AS 64500) at every
core. A core refuses the fabric's own prefixes and internal communities from it, and marks what
it accepts `65003:1`.

Routes that have gone down a link carry `65000:1` and never go up again.

The configurations have no comments: which links are closed to whom is stated by the route maps
only.
"""

import argparse
import itertools
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent

DOWN = "65000:1"
EXTERNAL = "65003:1"
TENANTS = 8
STYLES = ("deny", "block", "sender")
ZONES = 6
WAN_AS = 64500
# The probability that a link is in a zone, and the planes of its pod's aggregation routers over
# which every edge router must be reachable from the cores, for every set of one or two tenants.
CLOSED = {4: 0.4, 20: 0.4, 40: 0.4}
PLANES = {4: 2, 20: 4, 40: 8}


def asn(role, p=0, i=0):
    if role == "core":
        return 4200100000 + i
    return 4200000000 + 1000 * p + (100 if role == "aggr" else 200) + i


def topology(k):
    """The routers, in the order that numbers their loopbacks, and the links, in the order that
    numbers their addresses: (upper router, lower router)."""
    h = k // 2
    hosts = [f"core{c}" for c in range(h * h)]
    for p in range(k):
        hosts += [f"aggr{p}_{i}" for i in range(h)] + [f"edge{p}_{x}" for x in range(h)]
    links = [(f"core{c}", f"aggr{p}_{i}") for p in range(k) for i in range(h)
             for c in range(i * h, (i + 1) * h)]
    links += [(f"aggr{p}_{i}", f"edge{p}_{x}") for p in range(k) for i in range(h)
              for x in range(h)]
    return hosts, links


def role(host):
    if host.startswith("core"):
        return ("core", None, int(host[4:]))
    p, i = host[4:].split("_")
    return (host[:4], int(p), int(i))


TAG_SETS = [frozenset(s) for n in (1, 2) for s in itertools.combinations(range(1, TENANTS + 1), n)]


class Assignment:
    """The tenants of the edge routers, the tenants each link is closed to and each router's
    style, drawn at random. Links are then reopened, one at a time and at random, until what
    the experiments' theorems say holds (`missing`)."""

    def __init__(self, network, k):
        self.network, self.k, self.h = network, k, k // 2
        rng = random.Random(f"{network}-{k}-1")
        self.hosts, self.links = topology(k)
        # Edge routers tag what they announce as they send it, so they cannot check it before.
        self.style = {h: rng.choice(STYLES[:2] if h.startswith("edge") else STYLES)
                      for h in self.hosts}
        self.tenants = {h: sorted(rng.sample(range(1, TENANTS + 1), rng.choice((1, 2))))
                        for h in self.hosts if h.startswith("edge")}
        zones = [sorted(rng.sample(range(1, TENANTS + 1), rng.choice((1, 2))))
                 for _ in range(ZONES)]
        self.closed = {l: (rng.choice(zones) if rng.random() < CLOSED[k] else [])
                       for l in self.links}
        self.reopened = 0
        while True:
            bad = self.missing()
            if not bad:
                break
            # Reopen a link for some of the failures of this round.
            for tags, candidates in rng.sample(bad, max(1, len(bad) // 4)):
                closed = [l for l in candidates if tags & set(self.closed[l])]
                if closed:
                    self.closed[rng.choice(closed)] = []
                    self.reopened += 1

    def open(self, link, tags):
        return not tags & set(self.closed[link])

    def planes(self, tags):
        """For each edge router, the planes `i` over which routes with `tags` reach it from the
        cores: some core of the plane and the pod's aggregation router `i`, by open links."""
        h = self.h
        out = {}
        for p in range(self.k):
            up = [any(self.open((f"core{c}", f"aggr{p}_{i}"), tags)
                      for c in range(i * h, (i + 1) * h)) for i in range(h)]
            for x in range(h):
                out[f"edge{p}_{x}"] = [i for i in range(h) if up[i]
                                       and self.open((f"aggr{p}_{i}", f"edge{p}_{x}"), tags)]
        return out

    def missing(self):
        """What does not hold yet: pairs of a tag set and the links one of which to reopen."""
        k, h, bad = self.k, self.h, []
        if self.network == "exits":
            for tags in TAG_SETS:
                for e, planes in self.planes(tags).items():
                    if len(planes) < PLANES[k]:
                        _, p, x = role(e)
                        bad.append((tags, [l for i in range(h) if i not in planes for l in
                                           [(f"aggr{p}_{i}", e), (f"core{i * h}", f"aggr{p}_{i}")]]))
            return bad
        # `tenants`: every edge router reaches every other's servers.
        for e, ts in self.tenants.items():
            _, p, x = role(e)
            tags = frozenset(ts)
            cores = {}
            for i in range(h):
                if self.open((f"aggr{p}_{i}", e), tags):
                    cores[i] = [c for c in range(i * h, (i + 1) * h)
                                if self.open((f"core{c}", f"aggr{p}_{i}"), tags)]
            for q in range(k):
                have = [i for i in cores if q == p or any(
                    self.open((f"core{c}", f"aggr{q}_{i}"), tags) for c in cores[i])]
                for y in range(h):
                    f = f"edge{q}_{y}"
                    if f != e and not any(self.open((f"aggr{q}_{i}", f), tags) for i in have):
                        i = (x + y) % h
                        cand = [(f"aggr{p}_{i}", e), (f"aggr{q}_{i}", f)]
                        if q != p:
                            cand += [(f"core{i * h}", f"aggr{p}_{i}"), (f"core{i * h}", f"aggr{q}_{i}")]
                        bad.append((tags, cand))
        return bad


def addresses(k):
    """Loopbacks in 172.16.0.0/16, server subnets 10.<pod>.<x>.0/24, links /31s from
    100.64.0.0/16, WAN links /31s from 198.18.0.0/16."""
    hosts, links = topology(k)
    loopback = {h: f"172.16.{n >> 8}.{n & 255}" for n, h in enumerate(hosts)}
    iface = {h: [] for h in hosts}
    for n, (a, b) in enumerate(links):
        ipa, ipb = (f"100.64.{m >> 8}.{m & 255}" for m in (2 * n, 2 * n + 1))
        iface[a].append((ipa, b, ipb))
        iface[b].append((ipb, a, ipa))
    return loopback, iface


def wan_addresses(c):
    return tuple(f"198.18.{m >> 8}.{m & 255}" for m in (2 * c, 2 * c + 1))


def config(host, a, loopback, iface):
    tier, p, idx = role(host)
    style = a.style[host]
    wan = tier == "core" and a.network == "exits"
    out = ["!", "version 15.2", "!", f"hostname {host}", "!",
           "interface Loopback0", f" ip address {loopback[host]} 255.255.255.255", "!"]
    for n, (ip, nbr, _) in enumerate(iface[host]):
        out += [f"interface GigabitEthernet0/{n}", f" description to {nbr}",
                f" ip address {ip} 255.255.255.254", " no shutdown", "!"]
    if tier == "edge":
        out += ["interface GigabitEthernet1/0", " description servers",
                f" ip address 10.{p}.{idx}.1 255.255.255.0", " no shutdown", "!"]
    if wan:
        out += ["interface GigabitEthernet2/0", " description to the WAN",
                f" ip address {wan_addresses(idx)[0]} 255.255.255.254", " no shutdown", "!"]
    out += [f"router bgp {asn(tier, p or 0, idx)}", f" bgp router-id {loopback[host]}",
            " bgp log-neighbor-changes", f" network {loopback[host]} mask 255.255.255.255"]
    if tier == "edge":
        out.append(f" network 10.{p}.{idx}.0 mask 255.255.255.0")
    for ip, nbr, nip in iface[host]:
        ntier, np_, nidx = role(nbr)
        out += [f" neighbor {nip} remote-as {asn(ntier, np_ or 0, nidx)}",
                f" neighbor {nip} description {nbr}", f" neighbor {nip} send-community",
                f" neighbor {nip} route-map FROM-{nbr.upper()} in",
                f" neighbor {nip} route-map TO-{nbr.upper()} out"]
    if wan:
        nip = wan_addresses(idx)[1]
        out += [f" neighbor {nip} remote-as {WAN_AS}", f" neighbor {nip} description WAN",
                f" neighbor {nip} route-map FROM-WAN in", f" neighbor {nip} route-map TO-WAN out"]
    out += ["!", f"ip community-list standard DOWN permit {DOWN}"]
    out += [f"ip community-list standard TENANT-{t} permit 65100:{t}" for t in range(1, TENANTS + 1)]
    out.append("!")

    maps = []

    def route_map(name, clauses):
        """`clauses`: (action, lines) each."""
        for n, (action, lines) in enumerate(clauses):
            maps.append(f"route-map {name} {action} {10 * (n + 1)}")
            maps.extend(f" {l}" for l in lines)
        maps.append("!")

    for _, nbr, _ in iface[host]:
        ntier, N = role(nbr)[0], nbr.upper()
        link = (host, nbr) if (host, nbr) in a.closed else (nbr, host)
        closed = a.closed[link]
        up = tier == "edge" or (tier == "aggr" and ntier == "core")      # sending goes up
        # What is sent.
        clauses = [("deny", ["match community DOWN"])] if up else []
        if style == "sender":
            clauses += [("deny", [f"match community TENANT-{t}"]) for t in closed]
        sets = [] if up else [f"set community {DOWN} additive"]
        if tier == "edge":
            sets = ["set community " + " ".join(f"65100:{t}" for t in a.tenants[host]) + " additive"]
        route_map(f"TO-{N}", clauses + [("permit", sets)])
        # What is accepted. A sender of the style `sender` has checked the link itself.
        check = [] if a.style[nbr] == "sender" else closed
        below = not up                       # what a lower neighbor sends has never gone down
        if style == "block":
            block = ([DOWN] if below else []) + [f"65100:{t}" for t in check]
            for c in block:
                out.append(f"ip community-list standard BLOCK-{N} permit {c}")
            clauses = [("deny", [f"match community BLOCK-{N}"])] if block else []
        else:
            clauses = [("deny", ["match community DOWN"])] if below else []
            clauses += [("deny", [f"match community TENANT-{t}"]) for t in check]
        if tier == "aggr":
            pref = {"deny": (200, 100), "block": (150, 120), "sender": (200, 100)}[style]
            sets = [f"set local-preference {pref[0] if ntier == 'edge' else pref[1]}"]
        else:
            sets = []
        if style == "block":
            sets.append("set metric 10")
        if style == "sender":
            sets.append(f"set community 65010:{p if p is not None else 100} additive")
        route_map(f"FROM-{N}", clauses + [("permit", sets)])

    if wan:
        out += [f"ip community-list standard INTERNAL permit {DOWN}",
                f"ip community-list standard INTERNAL permit {EXTERNAL}",
                f"ip community-list standard EXTERNAL permit {EXTERNAL}"]
        out += [f"ip community-list standard TENANTS permit 65100:{t}" for t in range(1, TENANTS + 1)]
        out += ["ip prefix-list FABRIC seq 5 permit 10.0.0.0/8 le 32",
                "ip prefix-list FABRIC seq 10 permit 172.16.0.0/12 le 32",
                "ip prefix-list FABRIC seq 15 permit 100.64.0.0/10 le 32",
                "ip prefix-list FABRIC seq 20 permit 198.18.0.0/15 le 32"]
        prefixes = ("deny", ["match ip address prefix-list FABRIC"])
        internal = ("deny", ["match community INTERNAL"])
        mark = f"set community {EXTERNAL} additive"
        route_map("FROM-WAN", {
            "deny": [prefixes, internal, ("permit", ["set local-preference 80", mark])],
            "block": [internal, prefixes, ("permit", ["set local-preference 90", "set metric 10", mark])],
            "sender": [prefixes, internal,
                       ("permit", ["match community TENANTS", "set local-preference 80", mark])],
        }[style])
        route_map("TO-WAN", [("deny", ["match community EXTERNAL"]), ("permit", [])])
    out.append("!")
    return "\n".join(out + maps + ["end", ""])


def facts(a):
    n = sum(1 for z in a.closed.values() if z)
    print(f"{a.network}, k={a.k}: {len(a.hosts)} routers, {len(a.links)} links, {n} closed to "
          f"some tenant, {a.reopened} reopened")
    least = min(len(v) for s in TAG_SETS for v in a.planes(s).values())
    print(f"  fewest planes from the cores to an edge router, over all tag sets: {least}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("network", choices=("tenants", "exits"))
    ap.add_argument("k", type=int, nargs="+", choices=(4, 20, 40))
    ap.add_argument("--facts", action="store_true", help="print, write nothing")
    args = ap.parse_args()
    for k in args.k:
        a = Assignment(args.network, k)
        facts(a)
        if args.facts:
            continue
        out = HERE / "spec" / args.network / f"k{k}" / "configs"
        out.mkdir(parents=True, exist_ok=True)
        for f in out.glob("*.cfg"):
            f.unlink()
        loopback, iface = addresses(k)
        for host in a.hosts:
            (out / f"{host}.cfg").write_text(config(host, a, loopback, iface))


if __name__ == "__main__":
    main()
