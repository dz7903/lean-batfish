"""Write the networks of the third part of the scaling experiment: random connections (plan.md).

`S` sites and `L` security levels, with an inner gateway for every site and level, as in `generate.py`; but an
inner gateway has tunnels to exactly ten others (`DEGREE`), chosen at random among all inner gateways of the
network, of any site and any level. The graph is drawn in two steps:

1. in every level the sites are paired at random, so that each inner gateway has one tunnel to
   a gateway of its level at another site, and the network has the property;
2. nine more tunnels for each gateway, to random others (a random regular graph), of the same level or not.

The ten tunnels of a gateway are numbered in a random order. The seed is fixed: the output is always the same.

Usage: .venv/bin/python experiments/levels/generate_random.py [SIZE ...]        (default: all of SIZES)

`4x4`, `8x8`, `16x16`: Cisco configurations in `spec/<size>r/configs/` and, from a running Batfish, its model of them in
`export/`, as in `generate.py`. `100x100`, `1000x1000`: only the table of the connections, `spec/<size>r/links.txt`;
`Model.lean` there gives a gateway's configuration from its line of the table.
"""

import hashlib
import json
import logging
import random
import shutil
import sys
import tempfile
from pathlib import Path

from generate import IKE, end, interface, ip, labels, outer_gw, outer_ip, tunnel

SPEC = Path(__file__).resolve().parent / "spec"
DEGREE = 10
SIZES = ["4x4", "8x8", "16x16", "100x100", "1000x1000"]


def draw(S: int, L: int) -> list[list[int]]:
    """The peers of every inner gateway, by rank: `(s - 1) * L + (l - 1)`."""
    rng = random.Random(f"levels-{S}x{L}")
    N = S * L
    peers = [set() for _ in range(N)]
    for l in range(L):
        sites = list(range(S))
        rng.shuffle(sites)
        for a, b in zip(sites[::2], sites[1::2]):
            peers[a * L + l].add(b * L + l)
            peers[b * L + l].add(a * L + l)
    # Pair the free ends at random. A pair that is no new link is broken up again, with a random link in its place.
    ends = [g for g in range(N) for _ in range(DEGREE - 1)]
    rng.shuffle(ends)
    links, bad = [], []
    for a, b in zip(ends[::2], ends[1::2]):
        if a == b or b in peers[a]:
            bad.append((a, b))
        else:
            peers[a].add(b)
            peers[b].add(a)
            links.append((a, b))
    while bad:
        a, b = bad.pop()
        while True:
            k = rng.randrange(len(links))
            c, d = links[k] if rng.random() < 0.5 else links[k][::-1]
            if len({a, c}) == 2 and len({b, d}) == 2 and c not in peers[a] and d not in peers[b] and {a, c} != {b, d}:
                break
        peers[c].remove(d)
        peers[d].remove(c)
        links[k] = (a, c)
        links.append((b, d))
        for x, y in ((a, c), (b, d)):
            peers[x].add(y)
            peers[y].add(x)
    out = []
    for g, p in enumerate(peers):
        row = sorted(p)
        rng.shuffle(row)
        assert len(row) == DEGREE and g not in p and all(g in peers[q] for q in p)
        assert any(q % L == g % L for q in p)
        out.append(row)
    return out


def summary(S: int, L: int, rows: list[list[int]]) -> str:
    same = [sum(q % L == g % L for q in row) for g, row in enumerate(rows)]
    N = S * L
    return (f"{S}x{L}: {N} inner gateways, {N * DEGREE // 2} tunnels, {sum(same) // 2} within a level; "
            f"{sum(n == 1 for n in same)} gateways ({100 * sum(n == 1 for n in same) / N:.0f}%) have only one of their level, "
            f"the most is {max(same)}")


def configs(S: int, L: int, rows: list[list[int]]) -> dict[str, str]:
    sites, levels = range(1, S + 1), range(1, L + 1)
    name = lambda g: f"{g // L + 1}-{g % L + 1}"
    inner_ip = lambda g: ip((100, 64), 4 * g + 1)
    inner_gw = lambda g: ip((100, 64), 4 * g + 2)
    nets = {pair: n for n, pair in enumerate(sorted({(min(g, q), max(g, q)) for g, row in enumerate(rows) for q in row}))}
    out = {}
    for g, row in enumerate(rows):
        s, l = g // L + 1, g % L + 1
        out[f"h{s}-{l}"] = f"""!
hostname h{s}-{l}
!
interface Loopback0
 ip address 10.{s}.{l}.1 255.255.255.255
!
{interface(0, f"i{s}-{l}", f"10.{s}.{l}.254")}ip route 0.0.0.0 0.0.0.0 10.{s}.{l}.253
!
end
"""
        c = f"!\nhostname i{s}-{l}\n!\n" + IKE
        for q in row:
            c += end(f"i{name(q)}", inner_ip(q), f"i{name(min(g, q))}_i{name(max(g, q))}", inner_ip(g))
        c += """crypto ipsec transform-set AES256-SHA256 esp-aes 256 esp-sha256-hmac
 mode tunnel
!
crypto ipsec profile INNER-VPN
 set transform-set AES256-SHA256
 set pfs group14
!
"""
        for n, q in enumerate(row, 1):
            net = nets[min(g, q), max(g, q)]
            c += tunnel(n, f"i{name(q)}", ip((172, 16), 4 * net + (1 if g < q else 2)), inner_ip(g), inner_ip(q), "INNER-VPN")
        c += interface(0, f"o{s}", inner_ip(g)) + interface(1, f"h{s}-{l}", f"10.{s}.{l}.253")
        c += f"ip route 10.{s}.{l}.0 255.255.255.0 10.{s}.{l}.254\n"
        c += f"ip route 100.64.0.0 255.192.0.0 {inner_gw(g)}\n"
        for n, q in enumerate(row, 1):
            net = f"10.{q // L + 1}.{q % L + 1}.0 255.255.255.0"
            c += f"ip route {net} Tunnel{n}\nip route {net} Null0 250\n"
        out[f"i{s}-{l}"] = c + "!\nend\n"
    for s in sites:
        others = [t for t in sites if t != s]
        c = f"!\nhostname o{s}\n!\n" + IKE
        for t in others:
            c += end(f"o{t}", outer_ip(t), f"outer-{min(s, t)}-{max(s, t)}", outer_ip(s))
        c += """crypto ipsec transform-set AES128-SHA esp-aes esp-sha-hmac
 mode tunnel
!
crypto ipsec profile OUTER-VPN
 set transform-set AES128-SHA
 set pfs group14
!
"""
        for t in others:
            net = (min(s, t) - 1) * S + max(s, t) - 1
            c += tunnel(t, f"o{t}", ip((172, 24), 4 * net + (1 if s < t else 2)), outer_ip(s), outer_ip(t), "OUTER-VPN")
        c += interface(0, "core", outer_ip(s))
        for l in levels:
            c += interface(l, f"i{s}-{l}", inner_gw((s - 1) * L + l - 1))
        c += f"ip route 0.0.0.0 0.0.0.0 {outer_gw(s)}\n"
        for t in others:
            for l in levels:
                net = f"{ip((100, 64), 4 * ((t - 1) * L + l - 1))} 255.255.255.252"
                c += f"ip route {net} Tunnel{t}\nip route {net} Null0 250\n"
        out[f"o{s}"] = c + "!\nend\n"
    out["core"] = "!\nhostname core\n!\n" + "".join(interface(s, f"o{s}", outer_gw(s)) for s in sites) + "end\n"
    return out


def write_links(S: int, L: int, rows: list[list[int]]) -> None:
    folder = SPEC / f"{S}x{L}r"
    folder.mkdir(parents=True, exist_ok=True)
    text = "".join(" ".join(f"{q // L + 1}-{q % L + 1}" for q in row) + "\n" for row in rows)
    (folder / "links.txt").write_text(text)
    digest = hashlib.sha256(text.encode()).hexdigest() + "  links.txt\n"
    recorded = folder / "links.sha256"
    if recorded.exists() and recorded.read_text() != digest:
        sys.exit(f"{folder.name}: links.txt differs from the recorded one")
    recorded.write_text(digest)


def export(S: int, L: int, rows: list[list[int]], bf) -> None:
    folder = SPEC / f"{S}x{L}r"
    shutil.rmtree(folder / "configs", ignore_errors=True)
    (folder / "configs").mkdir(parents=True)
    texts = configs(S, L, rows)
    for host, text in texts.items():
        (folder / "configs" / f"{host}.cfg").write_text(text)
    (folder / "Labels.lean").write_text(labels(S, L))
    (folder / "export").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(folder / "configs", Path(tmp) / "s" / "configs")
        bf.init_snapshot(str(Path(tmp) / "s"), name="s", overwrite=True)
    for name in ("viModel", "layer3Edges", "ospfEdges", "bgpEdges"):
        answer = dict(getattr(bf.q, name)().answer(snapshot="s"))
        answer.get("question", {}).get("instance", {}).pop("instanceName", None)
        (folder / "export" / f"{name}.json").write_text(json.dumps(answer) + "\n")
    issues = bf.q.initIssues().answer(snapshot="s").frame()
    status = bf.q.ipsecSessionStatus().answer(snapshot="s").frame()
    established = {(r["Node"], r["Remote_Node"]) for _, r in status.iterrows() if r["Status"] == "IPSEC_SESSION_ESTABLISHED"}
    name = lambda g: f"i{g // L + 1}-{g % L + 1}"
    want = {(name(g), name(q)) for g, row in enumerate(rows) for q in row}
    want |= {(f"o{s}", f"o{t}") for s in range(1, S + 1) for t in range(1, S + 1) if s != t}
    size_mb = (folder / "export" / "viModel.json").stat().st_size / 1e6
    print(f"  {len(texts)} devices, {len(issues)} issues, Batfish's sessions are as drawn: {established == want}; {size_mb:.1f} MB", flush=True)
    if established != want:
        sys.exit(f"{S}x{L}: not as designed")


def main() -> None:
    bf = None
    for size in sys.argv[1:] or SIZES:
        S, L = map(int, size.split("x"))
        rows = draw(S, L)
        print(summary(S, L, rows), flush=True)
        if S * L > 256:
            write_links(S, L, rows)
            continue
        if bf is None:
            from pybatfish.client.session import Session
            logging.disable(logging.WARNING)
            bf = Session(host="localhost")
            bf.set_network("levels")
        export(S, L, rows, bf)


if __name__ == "__main__":
    main()
