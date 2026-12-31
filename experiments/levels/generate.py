"""Write and export the networks of the scaling experiment: `S` sites with `L` security levels.

Each site has one inner network at each level, with a router (`h2-1`: site 2, level 1) and an
inner gateway (`i2-1`); the inner gateways of a site share its outer gateway (`o2`), and the
outer gateways meet at one core router (`core`). An inner gateway has a tunnel to the inner
gateway of its level at every other site, with a key of its own, and an outer gateway one to
every other outer gateway. The design is that of `tools/ipsec_levels.py`, without comments, and
with addresses that leave room for more sites and levels.

Usage: .venv/bin/python experiments/levels/generate.py [SxL[-FAULT] ...]     (default: SIZES and FAULTY)

Writes `spec/<S>x<L>/configs/` and, from a running Batfish (`tools/batfish/run.sh`), the model's
inputs in `spec/<S>x<L>/export/`, and checks Batfish's own IPsec sessions against the design.
"""

import json
import logging
import shutil
import sys
import tempfile
from pathlib import Path

SPEC = Path(__file__).resolve().parent / "spec"
SIZES = ["1x1", "2x1", "2x2", "4x4", "8x8", "16x16"]
# The networks of the second part: a size and a fault.
#   group     the inner gateway i3-2 offers another Diffie-Hellman group than all others
#   key       every inner gateway puts its own site first in the text of a key, so no two ends agree
#   label     the inner network behind i2-3 is labelled with a level that no other network has
#   harmless  i3-2 has another key for i1-2 only: that tunnel fails, but both have other partners
FAULTY = ["4x4-group", "16x16-group", "4x4-key", "16x16-label", "4x4-harmless"]

IKE = """crypto isakmp policy 10
 encr aes 256
 hash sha
 authentication pre-share
 group 14
 lifetime 28800
!
"""


def ip(base: tuple[int, int], offset: int) -> str:
    return f"{base[0]}.{base[1] + (offset >> 16)}.{offset >> 8 & 255}.{offset & 255}"


def inner_ip(s, l):
    return ip((100, 64), 256 * s + 4 * l + 1)


def inner_gw(s, l):
    return ip((100, 64), 256 * s + 4 * l + 2)


def outer_ip(s):
    return ip((203, 0), 4 * s + 1)


def outer_gw(s):
    return ip((203, 0), 4 * s + 2)


def end(peer, peer_ip, key, local_ip):
    return f"""crypto keyring KEYRING-{peer}
  pre-shared-key address {peer_ip} key {key}
  local-address {local_ip}
!
crypto isakmp profile TO-{peer}
   keyring KEYRING-{peer}
   match identity address {peer_ip} 255.255.255.255
   local-address {local_ip}
!
"""


def tunnel(n, peer, address, source, destination, profile):
    return f"""interface Tunnel{n}
 description IPsec tunnel to {peer}
 ip address {address} 255.255.255.252
 tunnel source {source}
 tunnel mode ipsec ipv4
 tunnel destination {destination}
 tunnel protection ipsec profile {profile}
!
"""


def interface(n, to, address):
    return f"""interface GigabitEthernet0/{n}
 description to {to}
 ip address {address} 255.255.255.252
!
"""


def inner_key(s: int, l: int, t: int, fault: str) -> str:
    if fault == "key":
        return f"level{l}-{s}-{t}"
    if fault == "harmless" and (s, l, t) == (3, 2, 1):
        return "level2-1-3-old"
    return f"level{l}-{min(s, t)}-{max(s, t)}"


def configs(S: int, L: int, fault: str = "") -> dict[str, str]:
    sites, levels = range(1, S + 1), range(1, L + 1)
    out = {}
    for s in sites:
        others = [t for t in sites if t != s]
        for l in levels:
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
            c = f"!\nhostname i{s}-{l}\n!\n"
            c += IKE.replace("group 14", "group 5") if fault == "group" and (s, l) == (3, 2) else IKE
            for t in others:
                c += end(f"i{t}-{l}", inner_ip(t, l), inner_key(s, l, t, fault), inner_ip(s, l))
            c += """crypto ipsec transform-set AES256-SHA256 esp-aes 256 esp-sha256-hmac
 mode tunnel
!
crypto ipsec profile INNER-VPN
 set transform-set AES256-SHA256
 set pfs group14
!
"""
            for t in others:
                net = ((l - 1) * S + min(s, t) - 1) * S + max(s, t) - 1
                c += tunnel(t, f"i{t}-{l}", ip((172, 16), 4 * net + (1 if s < t else 2)), inner_ip(s, l),
                            inner_ip(t, l), "INNER-VPN")
            c += interface(0, f"o{s}", inner_ip(s, l)) + interface(1, f"h{s}-{l}", f"10.{s}.{l}.253")
            c += f"ip route 10.{s}.{l}.0 255.255.255.0 10.{s}.{l}.254\n"
            c += f"ip route 100.64.0.0 255.255.0.0 {inner_gw(s, l)}\n"
            for t in others:
                c += f"ip route 10.{t}.{l}.0 255.255.255.0 Tunnel{t}\n"
                c += f"ip route 10.{t}.{l}.0 255.255.255.0 Null0 250\n"
            out[f"i{s}-{l}"] = c + "!\nend\n"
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
            c += tunnel(t, f"o{t}", ip((172, 24), 4 * net + (1 if s < t else 2)), outer_ip(s), outer_ip(t),
                        "OUTER-VPN")
        c += interface(0, "core", outer_ip(s))
        for l in levels:
            c += interface(l, f"i{s}-{l}", inner_gw(s, l))
        c += f"ip route 0.0.0.0 0.0.0.0 {outer_gw(s)}\n"
        for t in others:
            c += f"ip route 100.64.{t}.0 255.255.255.0 Tunnel{t}\n"
            c += f"ip route 100.64.{t}.0 255.255.255.0 Null0 250\n"
        out[f"o{s}"] = c + "!\nend\n"
    out["core"] = "!\nhostname core\n!\n" + "".join(
        interface(s, f"o{s}", outer_gw(s)) for s in sites) + "end\n"
    return out


def labels(S: int, L: int, fault: str = "") -> str:
    """`Labels.lean`: the inner networks, as a person would list them."""
    level = lambda s, l: L + 1 if fault == "label" and (s, l) == (2, 3) else l
    nets = [f'⟨"i{s}-{l}", {s}, {level(s, l)}⟩' for s in range(1, S + 1) for l in range(1, L + 1)]
    lines = [", ".join(nets[i:i + 5]) for i in range(0, len(nets), 5)]
    return ("""import LeanBatfish.Semantics.SecurityLevels

/-! The inner networks of the company: the inner gateway of each, its site and its security level. -/

namespace Company

open LeanBatfish.Ipsec

def innerNetworks : List (InnerNetwork Nat Nat) :=
  [""" + ",\n   ".join(lines) + "]\n\nend Company\n")


def export(size: str, bf) -> None:
    folder = SPEC / size
    size_only, _, fault = size.partition("-")
    S, L = map(int, size_only.split("x"))
    shutil.rmtree(folder / "configs", ignore_errors=True)
    (folder / "configs").mkdir(parents=True)
    for host, text in configs(S, L, fault).items():
        (folder / "configs" / f"{host}.cfg").write_text(text)
    (folder / "Labels.lean").write_text(labels(S, L, fault))
    (folder / "export").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(folder / "configs", Path(tmp) / "s" / "configs")
        bf.init_snapshot(str(Path(tmp) / "s"), name="s", overwrite=True)
    q = bf.q
    for name in ("viModel", "layer3Edges", "ospfEdges", "bgpEdges"):
        answer = dict(getattr(q, name)().answer(snapshot="s"))
        answer.get("question", {}).get("instance", {}).pop("instanceName", None)
        (folder / "export" / f"{name}.json").write_text(json.dumps(answer) + "\n")
    issues = q.initIssues().answer(snapshot="s").frame()
    status = q.ipsecSessionStatus().answer(snapshot="s").frame()
    # Batfish also pairs a gateway with the ends that its peer has for third gateways, at the same
    # address: those sessions fail (`TunnelSetup` asks for the same two ends in both directions).
    established = {(r["Node"], r["Remote_Node"]) for _, r in status.iterrows()
                   if r["Status"] == "IPSEC_SESSION_ESTABLISHED"}
    failed = sum(r["Status"] != "IPSEC_SESSION_ESTABLISHED" for _, r in status.iterrows())
    want = {(f"i{s}-{l}", f"i{t}-{l}") for s in range(1, S + 1) for t in range(1, S + 1)
            for l in range(1, L + 1) if s != t}
    broken = {"group": lambda p: "i3-2" in p, "key": lambda p: True,
              "harmless": lambda p: set(p) == {"i3-2", "i1-2"}}.get(fault, lambda p: False)
    want = {p for p in want if not broken(p)}
    want |= {(f"o{s}", f"o{t}") for s in range(1, S + 1) for t in range(1, S + 1) if s != t}
    size_mb = (folder / "export" / "viModel.json").stat().st_size / 1e6
    print(f"{size}: {len(configs(S, L))} devices, {len(issues)} issues, Batfish has {len(established)} "
          f"sessions, and {failed} pairs of ends for different peers, as designed: {established == want}; {size_mb:.1f} MB", flush=True)
    if established != want:
        sys.exit(f"{size}: not as designed")


def main():
    from pybatfish.client.session import Session
    logging.disable(logging.WARNING)
    bf = Session(host="localhost")
    bf.set_network("levels")
    for size in sys.argv[1:] or SIZES + FAULTY:
        export(size, bf)


if __name__ == "__main__":
    main()
