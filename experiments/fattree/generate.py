"""Generate the Cisco IOS configurations of a company network whose links are closed to some classes of
AS paths.

    python3 experiments/fattree/generate.py 4 12
    python3 experiments/fattree/generate.py --facts 4 12
    python3 experiments/fattree/generate.py --check

writes `spec/regions/k<K>/configs/<host>.cfg`, one file per router. `--facts` prints what the assignment
implies (never given to an agent). `--check` compares the ways of writing each class on random paths, and the
exported regular expressions with the ones written here.

**Topology.** `k` regions behind internet gateways (`gw<i>`: 4 for 4 regions, 8 for 12). A region `r` has
2 hubs `hub<r>_<i>`, 3 distribution routers `dist<r>_<i>` and 4 branch routers `br<r>_<i>`. Links are drawn at
random between adjacent tiers: a hub has 3 gateways; a distribution router both hubs of its region and, one time
in two, a hub of the next region; a branch router 2 or 3 of its region's distribution routers. eBGP only, every
router in its own AS, one session per link. Every gateway has a BGP neighbor outside the network (AS 64500).

**Classes, generations, marks**: as in the fat trees of the branch `experiment-fattree-as-paths`, but with other
classes (`CLASSES`) and other regular expressions. The network is a test on which nothing was tuned: the
library was frozen before it was generated.
"""

import argparse
import json
import random
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent

DOWN = "65000:1"
EXTERNAL = "65003:1"
WAN_AS = 64500
INTERNAL_AS = "_42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]_"
P = "permit"
CLASSES = {
    1: [[(P, "_64500_(174|3257)_")],
        [(P, "_64500_174_"), (P, "_64500_3257_")],
        [(P, "_64500 (174|3257)( [0-9 ]*)?$")]],
    2: [[(P, "_64500( [0-9]+)?( [0-9]+)?$")],
        [(P, "_64500$"), (P, "_64500_[0-9]+$"), (P, "_64500_[0-9]+_[0-9]+$")],
        [(P, "_64500(| [0-9]+| [0-9]+ [0-9]+)$")]],
    3: [[(P, "_[0-9][0-9][0-9][0-9][0-9][0-9]+$")],
        [(P, "_[1-9][0-9]*[0-9][0-9][0-9][0-9][0-9]$")],
        [("deny", "_[0-9]$"), ("deny", "_[0-9][0-9]$"), ("deny", "_[0-9][0-9][0-9]$"),
         ("deny", "_[0-9][0-9][0-9][0-9]$"), ("deny", "_[0-9][0-9][0-9][0-9][0-9]$"), (P, "_[0-9]+$")]],
    4: [[(P, "_2914_6939_"), (P, "_6939_2914_")],
        [(P, "_(2914 6939|6939 2914)_")],
        [(P, "[^0-9](2914 6939|6939 2914)( |$)")]],
    5: [[(P, "_(6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$")],
        [("deny", "_6450[0-9]$"), ("deny", "_6451[01]$"), ("deny", "_6476[89]$"), ("deny", "_647[7-9][0-9]$"),
         (P, "_64[5-7][0-9][0-9]$")],
        [(P, "_6451[2-9]$"), (P, "_64(5[2-9]|6[0-9])[0-9]$"), (P, "_647([0-5][0-9]|6[0-7])$")]],
    6: [[(P, "_7018_[0-9]+_")],
        [(P, "_7018 .")],
        [(P, "_7018( [0-9]+)+$")]],
}
SPEC = {1: "(^| )64500 (174|3257)( |$)", 2: "(^| )64500( [0-9]+)?( [0-9]+)?$",
        3: " [0-9][0-9][0-9][0-9][0-9][0-9]+$", 4: " (2914 6939|6939 2914)( |$)",
        5: " (6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$", 6: " 7018 [0-9]"}
STYLES = ("deny", "block", "allow", "sender")
TIERS = ("gw", "hub", "dist", "br")
GATEWAYS = {4: 4, 12: 8}


def role(host):
    """(tier, region, index); gateways have no region."""
    m = re.fullmatch(r"gw(\d+)", host)
    if m:
        return ("gw", None, int(m[1]))
    m = re.fullmatch(r"(hub|dist|br)(\d+)_(\d+)", host)
    return (m[1], int(m[2]), int(m[3]))


def level(host):
    return TIERS.index(role(host)[0])


def asn(host):
    tier, r, i = role(host)
    return 4200100000 + i if tier == "gw" else 4200000000 + 1000 * r + 100 * TIERS.index(tier) + i


def topology(k, rng):
    """The routers, and the links (upper router, lower router)."""
    gws = [f"gw{i}" for i in range(GATEWAYS[k])]
    hosts, links = list(gws), []
    for r in range(k):
        hubs = [f"hub{r}_{i}" for i in range(2)]
        dists = [f"dist{r}_{i}" for i in range(3)]
        brs = [f"br{r}_{i}" for i in range(4)]
        hosts += hubs + dists + brs
        for h in hubs:
            links += [(g, h) for g in sorted(rng.sample(gws, 3), key=gws.index)]
        for d in dists:
            links += [(h, d) for h in hubs]
            if rng.random() < 0.5:
                links.append((f"hub{(r + 1) % k}_{rng.randrange(2)}", d))
        for b in brs:
            links += [(d, b) for d in sorted(rng.sample(dists, rng.choice((2, 3))))]
    return hosts, links


class Assignment:
    """The class each link is closed to and each router's style, drawn at random. Links are then moved to other
    classes, one at a time, until every branch router is reachable from a gateway for every class."""

    def __init__(self, k):
        self.k = k
        rng = random.Random(f"regions-{k}-1")
        self.hosts, self.links = topology(k, rng)
        self.style = {h: rng.choice(STYLES) for h in self.hosts}
        # A generation writes each class in one way.
        self.way = {h: {t: (STYLES.index(self.style[h]) + t) % 3 for t in CLASSES} for h in self.hosts}
        self.closed = {l: [rng.randrange(1, len(CLASSES) + 1)] for l in self.links}
        self.moves = 0
        while bad := self.missing():
            t, lost = rng.choice(bad)
            stuck = [l for l in self.links if l[1] == lost and self.closed[l] == [t]] or \
                    [l for l in self.links if l[1] == lost]
            self.closed[rng.choice(stuck)] = [rng.randrange(1, len(CLASSES) + 1)]
            self.moves += 1

    def reached(self, t):
        """The routers that a route of class `t` reaches from the gateways, going down."""
        have = {h for h in self.hosts if h.startswith("gw")}
        for _ in TIERS:
            have |= {b for a, b in self.links if a in have and t not in self.closed[a, b]}
        return have

    def missing(self):
        out = []
        for t in CLASSES:
            have = self.reached(t)
            out += [(t, h) for h in self.hosts if h not in have]
        return out


def addresses(a):
    """Loopbacks in 172.16.0.0/16, branch subnets 10.<region>.<i>.0/24, links /31s from 100.64.0.0/16, WAN
    links /31s from 198.18.0.0/16."""
    loopback = {h: f"172.16.{n >> 8}.{n & 255}" for n, h in enumerate(a.hosts)}
    iface = {h: [] for h in a.hosts}
    for n, (x, y) in enumerate(a.links):
        ipx, ipy = (f"100.64.{m >> 8}.{m & 255}" for m in (2 * n, 2 * n + 1))
        iface[x].append((ipx, y, ipy))
        iface[y].append((ipy, x, ipx))
    return loopback, iface


def wan_addresses(c):
    return tuple(f"198.18.{m >> 8}.{m & 255}" for m in (2 * c, 2 * c + 1))


def config(host, a, loopback, iface):
    tier, p, idx = role(host)
    style = a.style[host]
    wan = tier == "gw"
    out = ["!", "version 15.2", "!", f"hostname {host}", "!",
           "interface Loopback0", f" ip address {loopback[host]} 255.255.255.255", "!"]
    for n, (ip, nbr, _) in enumerate(iface[host]):
        out += [f"interface GigabitEthernet0/{n}", f" description to {nbr}",
                f" ip address {ip} 255.255.255.254", " no shutdown", "!"]
    if tier == "br":
        out += ["interface GigabitEthernet1/0", " description office",
                f" ip address 10.{p}.{idx}.1 255.255.255.0", " no shutdown", "!"]
    if wan:
        out += ["interface GigabitEthernet2/0", " description to the WAN",
                f" ip address {wan_addresses(idx)[0]} 255.255.255.254", " no shutdown", "!"]
    out += [f"router bgp {asn(host)}", f" bgp router-id {loopback[host]}",
            " bgp log-neighbor-changes", f" network {loopback[host]} mask 255.255.255.255"]
    if tier == "br":
        out.append(f" network 10.{p}.{idx}.0 mask 255.255.255.0")
    for ip, nbr, nip in iface[host]:
        out += [f" neighbor {nip} remote-as {asn(nbr)}",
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
        N = nbr.upper()
        link = (host, nbr) if (host, nbr) in a.closed else (nbr, host)
        closed = a.closed[link]
        up = level(nbr) < level(host)                                  # sending goes up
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
        sets = []
        if tier in ("hub", "dist"):
            # From below first; from above, the own region's hubs before the next region's.
            near = 120 if role(nbr)[1] in (None, p) else 90
            sets = [f"set local-preference {near if up else 200}"]
        if style == "block":
            sets.append("set metric 20")
        if style == "sender":
            sets.append(f"set community 65020:{p if p is not None else 100} additive")
        route_map(f"FROM-{N}", clauses + [("permit", match + sets)])

    if wan:
        out += [f"ip community-list standard INTERNAL permit {DOWN}",
                f"ip community-list standard INTERNAL permit {EXTERNAL}",
                f"ip community-list standard EXTERNAL permit {EXTERNAL}"]
        as_path_list("INTERNAL-AS", [("permit", INTERNAL_AS)])
        if style == "sender":
            as_path_list("KNOWN", accepting(CLASSES))
        out += ["ip prefix-list OWN seq 5 permit 10.0.0.0/8 le 32",
                "ip prefix-list OWN seq 10 permit 172.16.0.0/12 le 32",
                "ip prefix-list OWN seq 15 permit 100.64.0.0/10 le 32",
                "ip prefix-list OWN seq 20 permit 198.18.0.0/15 le 32"]
        prefixes = ("deny", ["match ip address prefix-list OWN"])
        internal = ("deny", ["match community INTERNAL"])
        fabric = ("deny", ["match as-path INTERNAL-AS"])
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
    print(f"k={a.k}: {len(a.hosts)} routers, {len(a.links)} links, {a.moves} moves")
    for t in CLASSES:
        print(f"  class {t}: {sum(1 for z in a.closed.values() if t in z)} links closed")


def check():
    """The ways of writing a class agree on random paths of the network, and Batfish read them as written."""
    rng = random.Random(2)
    java = lambda r: r.replace("_", "(,|\\{|\\}|^|$| )")
    ways = {t: [[(act, re.compile(java(r))) for act, r in w] for w in ws] for t, ws in CLASSES.items()}
    spec = {t: re.compile(r) for t, r in SPEC.items()}
    special = [174, 1174, 3257, 2914, 6939, 7018, 17018, 64500, 164500, 64511, 64512, 64599, 64700, 64767, 64768,
               99999, 100000, 394000, 4199999999, 1, 12, 123, 1234, 645, 6451, 42, 4200]
    seen = dict.fromkeys(CLASSES, 0)
    only = dict.fromkeys(CLASSES, 0)
    for _ in range(300000):
        inside = [4200003201, 4200003101, 4200100003][3 - rng.randrange(4):]
        path = inside + [WAN_AS] + [rng.choice(special) for _ in range(rng.randrange(6))]
        text = " ".join(map(str, path))
        have = []
        for t in CLASSES:
            want = bool(spec[t].search(text))
            seen[t] += want
            if want:
                have.append(t)
            for i, w in enumerate(ways[t]):
                got = next((act == P for act, r in w if r.search(text)), False)
                assert got == want, (t, i, text)
        if len(have) == 1:
            only[have[0]] += 1
    print("the ways agree; paths in each class:", seen, "and in it alone:", only)
    want = {java(r) for ws in CLASSES.values() for w in ws for _, r in w} | {java(INTERNAL_AS), ".*"}
    for f in HERE.glob("spec/regions/k*/export/viModel.json"):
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
        a = Assignment(k)
        facts(a)
        if args.facts:
            continue
        out = HERE / "spec" / "regions" / f"k{k}" / "configs"
        out.mkdir(parents=True, exist_ok=True)
        for f in out.glob("*.cfg"):
            f.unlink()
        loopback, iface = addresses(a)
        for host in a.hosts:
            (out / f"{host}.cfg").write_text(config(host, a, loopback, iface))


if __name__ == "__main__":
    main()
