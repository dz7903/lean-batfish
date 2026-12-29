"""Generate the Cisco IOS configurations of fat trees whose links are closed to some classes of
AS paths.

    python3 experiments/fattree/generate.py 4 20
    python3 experiments/fattree/generate.py --facts 4 20

writes `spec/paths/k<K>/configs/<host>.cfg`, one file per router. `--facts` prints what the
assignment implies (never given to an agent). `--check` compares the ways of writing each class
on random paths.

**Topology.** Al-Fares et al.'s fat tree: `(k/2)^2` cores `core<c>`, and in each pod `p < k` the
aggregation routers `aggr<p>_<i>` and the edge routers `edge<p>_<x>`, `i, x < k/2`. Every
aggregation router of a pod is linked to every edge router of the pod; core `c` is linked to
the aggregation router `c / (k/2)` of every pod. eBGP only, every router in its own AS, one
session per link. Every core has a BGP neighbor outside the network (a WAN router, AS 64500).

**Classes.** What the WAN announces is classed by its AS path (`CLASSES`): who originated it, and
through whom it came. A link may be *closed* to one or two classes (its zone): a route of one of
them does not cross it, in either direction. So which links a route may use depends on its AS
path.

**Generations of configurations.** The same intent is written in four ways, and every router
has one of them at random (`STYLES`): `deny` (the receiver refuses the closed classes, one clause
each), `block` (the receiver refuses one AS-path list), `allow` (the receiver accepts one AS-path
list, whose first lines deny), `sender` (the router does not send what the link is closed to; its
receivers do not check again). Every router also has its own way of writing each class
(`CLASSES[t]`): the ways agree on the paths that occur in the fabric (single ASes, the first of the
WAN's being 64500, after at most three ASes of the fabric).

Routes that have gone down a link carry `65000:1` and never go up again; what comes from the WAN
carries `65003:1`.

The configurations have no comments.
"""

import argparse
import itertools
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent

DOWN = "65000:1"
EXTERNAL = "65003:1"
WAN_AS = 64500
FABRIC_AS = "_42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]_"
# The classes of AS paths, each in the ways the routers write it: a way is the lines (action,
# regex) of an access list. The specification (`spec/Spec.lean`) has its own way, `SPEC`.
CLASSES = {
    1: [[("permit", "_646[0-4][0-9]$")],
        [("permit", "_(6460[0-9]|6461[0-9]|6462[0-9]|6463[0-9]|6464[0-9])$")],
        [("permit", "^[0-9 ]* 646[0-4][0-9]$")],
        [("deny", "_646[5-9][0-9]$"), ("permit", "_646[0-9][0-9]$")]],
    2: [[("permit", "_647[0-9][0-9]$")],
        [("permit", "_647[0-4][0-9]$"), ("permit", "_647[5-9][0-9]$")],
        [("permit", "64500 ([0-9]+ )*647[0-9][0-9]$")],
        [("permit", "[^0-9]647[0-9][0-9]$")]],
    3: [[("permit", "_(3356|1299)_")],
        [("permit", "_3356_"), ("permit", "_1299_")],
        [("permit", "_3356( |$)"), ("permit", "_1299( [0-9 ]*)?$")],
        [("permit", "[^0-9](3356|1299)_")]],
    4: [[("permit", "_6461_")],
        [("permit", "_6461( |$)")],
        [("permit", "^[0-9 ]* 6461( [0-9 ]*)?$")],
        [("permit", "_6461 [0-9]"), ("permit", "_6461$")]],
    5: [[("permit", "_11537_[0-9]+_")],
        [("permit", "[^0-9]11537 [1-9]")],
        [("permit", "_11537 .")],
        [("permit", "^[0-9 ]* 11537( [0-9]+)+$")]],
    6: [[("permit", "_65301_65302_")],
        [("permit", "_65301 65302( |$)")],
        [("permit", "_65301_65302_[0-9]"), ("permit", "_65301_65302$")],
        [("permit", "_65301 65302( [0-9]+)*$")]],
    7: [[("permit", "_65200_[0-9]+$")],
        [("permit", "_65200 [0-9]*$")],
        [("permit", "^[0-9 ]* 65200 [1-9][0-9]*$")],
        [("permit", "_65200 ([0-9]|[1-9][0-9]+)$")]],
    8: [[("permit", "_65400_65400_")],
        [("permit", "_65400 65400( |$)")],
        [("permit", "_65400( 65400)+( [0-9]+)*$")],
        [("permit", "( 65400)+ 65400_")]],
}
SPEC = {1: " 646[0-4][0-9]$", 2: " 647[0-9][0-9]$", 3: " (3356|1299)( |$)", 4: " 6461( |$)",
        5: " 11537 ", 6: " 65301 65302( |$)", 7: " 65200 [0-9]+$", 8: " 65400 65400( |$)"}
TENANTS = len(CLASSES)
STYLES = ("deny", "block", "allow", "sender")
# Every link is in a zone: closed to one class at 4 pods, to one or two at the others. For every
# class, every edge router is reachable from the cores over so many planes of its pod's
# aggregation routers. No link is open to every class, so no proof can keep to such links.
ZONES = 8
ZONE_SIZES = {4: (1,), 20: (1, 2), 40: (1, 2)}
PLANES = {4: 1, 20: 4, 40: 8}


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


TAG_SETS = [frozenset(s) for n in (1,) for s in itertools.combinations(range(1, TENANTS + 1), n)]


class Assignment:
    """The classes each link is closed to and each router's
    style, drawn at random. Links are then moved to other zones, one at a time and at random, until what
    the experiments' theorems say holds (`missing`)."""

    def __init__(self, network, k):
        self.network, self.k, self.h = network, k, k // 2
        rng = random.Random(f"{network}-{k}-1")
        self.hosts, self.links = topology(k)
        self.style = {h: rng.choice(STYLES) for h in self.hosts}
        # A generation writes each class in one way.
        self.way = {h: {t: (STYLES.index(self.style[h]) + t) % 4 for t in CLASSES}
                    for h in self.hosts}
        zones = [sorted({t} | set(rng.sample(sorted(CLASSES), rng.choice(ZONE_SIZES[k]) - 1)))
                 for t in range(1, ZONES + 1)]
        self.closed = {l: rng.choice(zones) for l in self.links}
        self.reopened = 0
        while True:
            bad = self.missing()
            if not bad:
                break
            # Move a link to another zone for some of the failures of this round.
            for tags, candidates in rng.sample(bad, max(1, len(bad) // 4)):
                closed = [l for l in candidates if tags & set(self.closed[l])]
                if closed:
                    self.closed[rng.choice(closed)] = rng.choice(zones)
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
        for tags in TAG_SETS:
            for e, planes in self.planes(tags).items():
                if len(planes) < PLANES[k]:
                    _, p, x = role(e)
                    bad.append((tags, [l for i in range(h) if i not in planes for l in
                                       [(f"aggr{p}_{i}", e), (f"core{i * h}", f"aggr{p}_{i}")]]))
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
    wan = tier == "core"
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
    lines = {t: CLASSES[t][a.way[host][t]] for t in CLASSES}

    def as_path_list(name, entries):
        out.extend(f"ip as-path access-list {name} {action} {regex}" for action, regex in entries)

    def refusing(classes):
        """Entries that deny the classes and permit the rest. A way with a `deny` line before
        cannot be negated line by line: its classic way is taken instead."""
        entries = []
        for t in classes:
            way = lines[t] if all(act == "permit" for act, _ in lines[t]) else CLASSES[t][0]
            entries += [("deny", regex) for _, regex in way]
        return entries + [("permit", ".*")]

    def accepting(classes):
        """Entries that permit the classes and deny the rest, with the same exception."""
        entries = []
        for t in classes:
            entries += lines[t] if all(act == "permit" for act, _ in lines[t]) else CLASSES[t][0]
        return entries

    used = sorted({t for _, nbr, _ in iface[host] for t in
                   a.closed.get((host, nbr), a.closed.get((nbr, host), []))})
    if style in ("deny", "sender"):
        for t in used:
            as_path_list(f"CLASS-{t}", lines[t])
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
            clauses += [("deny", [f"match as-path CLASS-{t}"]) for t in closed]
        sets = [] if up else [f"set community {DOWN} additive"]
        route_map(f"TO-{N}", clauses + [("permit", sets)])
        # What is accepted. A sender of the style `sender` has checked the link itself.
        check = [] if a.style[nbr] == "sender" else closed
        clauses = [] if up else [("deny", ["match community DOWN"])]  # from below: never down before
        match = []
        if check and style == "block":
            as_path_list(f"BLOCK-{N}", accepting(check))
            clauses += [("deny", [f"match as-path BLOCK-{N}"])]
        elif check and style == "allow":
            as_path_list(f"ALLOW-{N}", refusing(check))
            match = [f"match as-path ALLOW-{N}"]
        elif style == "sender":
            # What it would not send, it need not see twice: it checks as `deny` does.
            clauses += [("deny", [f"match as-path CLASS-{t}"]) for t in check]
        else:
            clauses += [("deny", [f"match as-path CLASS-{t}"]) for t in check]
        if tier == "aggr":
            pref = {"deny": (200, 100), "block": (150, 120), "allow": (180, 100),
                    "sender": (200, 100)}[style]
            sets = [f"set local-preference {pref[0] if ntier == 'edge' else pref[1]}"]
        else:
            sets = []
        if style == "block":
            sets.append("set metric 10")
        if style == "sender":
            sets.append(f"set community 65010:{p if p is not None else 100} additive")
        route_map(f"FROM-{N}", clauses + [("permit", match + sets)])

    if wan:
        out += [f"ip community-list standard INTERNAL permit {DOWN}",
                f"ip community-list standard INTERNAL permit {EXTERNAL}",
                f"ip community-list standard EXTERNAL permit {EXTERNAL}"]
        as_path_list("FABRIC-AS", [("permit", FABRIC_AS)])
        if style == "sender":
            as_path_list("KNOWN", accepting(CLASSES))
        out += ["ip prefix-list FABRIC seq 5 permit 10.0.0.0/8 le 32",
                "ip prefix-list FABRIC seq 10 permit 172.16.0.0/12 le 32",
                "ip prefix-list FABRIC seq 15 permit 100.64.0.0/10 le 32",
                "ip prefix-list FABRIC seq 20 permit 198.18.0.0/15 le 32"]
        prefixes = ("deny", ["match ip address prefix-list FABRIC"])
        internal = ("deny", ["match community INTERNAL"])
        fabric = ("deny", ["match as-path FABRIC-AS"])
        mark = f"set community {EXTERNAL} additive"
        route_map("FROM-WAN", {
            "deny": [prefixes, internal, fabric, ("permit", ["set local-preference 80", mark])],
            "block": [internal, fabric, prefixes, ("permit", ["set local-preference 90", "set metric 10", mark])],
            "allow": [prefixes, fabric, internal, ("permit", ["set local-preference 85", mark])],
            "sender": [prefixes, internal, fabric,
                       ("permit", ["match as-path KNOWN", "set local-preference 80", mark])],
        }[style])
        route_map("TO-WAN", [("deny", ["match community EXTERNAL"]), ("permit", [])])
    out.append("!")
    return "\n".join(out + maps + ["end", ""])


def facts(a):
    n = sum(1 for z in a.closed.values() if z)
    print(f"{a.network}, k={a.k}: {len(a.hosts)} routers, {len(a.links)} links, {n} closed to "
          f"some tenant, {a.reopened} moves")
    least = min(len(v) for s in TAG_SETS for v in a.planes(s).values())
    print(f"  fewest planes from the cores to an edge router, over all tag sets: {least}")


def check():
    """The ways of writing a class agree on random paths of the fabric."""
    import re
    rng = random.Random(1)
    java = lambda r: re.compile(r.replace("_", "(?:,|\\{|\\}|^|$| )"))
    ways = {t: [[(act, java(r)) for act, r in w] for w in ws] for t, ws in CLASSES.items()}
    spec = {t: re.compile(r) for t, r in SPEC.items()}
    special = [64600, 64649, 64650, 64700, 64799, 64800, 3356, 13356, 33561, 1299, 6461, 11537,
               65301, 65302, 65200, 65400, 646, 647, 64500, 1, 7, 42, 4199999999, 4100000000]
    seen = dict.fromkeys(CLASSES, 0)
    for _ in range(200000):
        fabric = [asn("aggr", 3, 1), asn("core", 0, 77), asn("edge", 3, 0)][:rng.randrange(4)]
        path = fabric + [WAN_AS] + [rng.choice(special) for _ in range(rng.randrange(6))]
        text = " ".join(map(str, path))
        for t in CLASSES:
            want = bool(spec[t].search(text))
            seen[t] += want
            for i, w in enumerate(ways[t]):
                got = next((act == "permit" for act, r in w if r.search(text)), False)
                assert got == want, (t, i, text)
    print("the ways agree; paths in each class:", seen)
    # Batfish reads the regexes as they are written here (it drops spaces at their ends).
    import json
    want = {r.replace("_", "(,|\\{|\\}|^|$| )") for ws in CLASSES.values() for w in ws for _, r in w}
    want |= {r.replace("_", "(,|\\{|\\}|^|$| )") for r in (FABRIC_AS, ".*")}
    for f in HERE.glob("spec/paths/k*/export/viModel.json"):
        got = {json.loads(m) for m in re.findall(r'"regex": ("(?:[^"\\\\]|\\\\.)*")', f.read_text())}
        assert got <= want, (f, got - want)
        print(f"{f.relative_to(HERE)}: {len(got)} regexes, all as written")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("k", type=int, nargs="*")
    ap.add_argument("--facts", action="store_true", help="print, write nothing")
    ap.add_argument("--check", action="store_true", help="compare the ways of writing the classes")
    args = ap.parse_args()
    if args.check:
        check()
    for k in args.k:
        a = Assignment("paths", k)
        facts(a)
        if args.facts:
            continue
        out = HERE / "spec" / "paths" / f"k{k}" / "configs"
        out.mkdir(parents=True, exist_ok=True)
        for f in out.glob("*.cfg"):
            f.unlink()
        loopback, iface = addresses(k)
        for host in a.hosts:
            (out / f"{host}.cfg").write_text(config(host, a, loopback, iface))


if __name__ == "__main__":
    main()
