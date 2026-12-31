"""Write the configurations of the `ipsec-levels` networks: inner networks at several sites,
each at a security level, joined level by level by nested IPsec tunnels.

Each site has inner networks, tagged with a level. An inner network has a router (`ha1`) and
an inner gateway (`ia1`); the inner gateways of a site share its outer gateway (`oa`), and the
outer gateways meet at one core router (`core`). There are two layers of tunnels:

* an inner gateway has a tunnel to every inner gateway of the same level at another site, with
  a pre-shared key of its own, and sends that network's space into it;
* an outer gateway has a tunnel to every other outer gateway, which carries the inner ones.

An inner gateway routes nothing else: it has no route to the networks of other levels.

Each tunnel has one number, and is `Tunnel<number>` at both of its ends: 1, 2, ... for the inner
tunnels, in the order of the inner networks, and the numbers after those for the outer ones.

Addresses: inner network K of site S is 10.S.K.0/24; the inner gateways of site S are in
100.64.S.0/24; the outer gateways are in 203.0.113.0/24. All routing is static.

Usage:
    python3 tools/ipsec_levels.py [NETWORK ...]

Writes `networks/<name>/configs/`; then run `tools/export.py` and `tools/model.py`.
"""

import argparse

from common import NETWORKS

# For each network: its inner networks, as (site, number in the site, level).
LEVELS = {
    "ipsec-levels": [("a", 1, "s1"), ("a", 2, "s2"), ("b", 1, "s1"), ("b", 2, "s2")],
    # Sites with several networks of one level, and levels some sites lack.
    "ipsec-levels3": [("a", 1, "s1"), ("a", 2, "s2"), ("a", 3, "s3"),
                      ("b", 1, "s1"), ("b", 2, "s2"),
                      ("c", 1, "s1"), ("c", 2, "s1"), ("c", 3, "s3")],
}

IKE_POLICY = """! IKE phase 1: how the ends of a tunnel authenticate each other.
crypto isakmp policy 10
 encr aes 256
 hash sha
 authentication pre-share
 group 14
 lifetime 28800
!
"""


def number(site: str) -> int:
    return ord(site) - ord("a") + 1


def keyring(peer: str, peer_ip: str, key: str, local_ip: str) -> str:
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


def tunnel(n: int, peer: str, ip: str, source: str, destination: str, profile: str) -> str:
    return f"""interface Tunnel{n}
 description IPsec tunnel to {peer}
 ip address {ip} 255.255.255.252
 tunnel source {source}
 tunnel mode ipsec ipv4
 tunnel destination {destination}
 tunnel protection ipsec profile {profile}
!
"""


def interface(n: int, description: str, ip: str) -> str:
    return f"""interface GigabitEthernet0/{n}
 description to {description}
 ip address {ip} 255.255.255.252
!
"""


def configs(networks: list[tuple[str, int, str]]) -> dict[str, str]:
    sites = sorted({s for s, _, _ in networks})
    out = {}
    inner = [(i, j) for i, (s, _, l) in enumerate(networks)
             for j, (t, _, m) in enumerate(networks) if i < j and s != t and l == m]
    outer = [(s, t) for s in sites for t in sites if s < t]

    def inner_number(i, j):
        return inner.index((min(i, j), max(i, j))) + 1

    def outer_number(s, t):
        return len(inner) + outer.index((min(s, t), max(s, t))) + 1

    def inner_ip(s, k):
        return f"100.64.{number(s)}.{4 * k + 1}"

    def outer_ip(s):
        return f"203.0.113.{4 * number(s) + 1}"

    def key(prefix, x, y):
        return f"{prefix}-{min(x, y)}-{max(x, y)}"

    for i, (s, k, level) in enumerate(networks):
        site, net = s.upper(), f"10.{number(s)}.{k}"
        out[f"h{s}{k}"] = f"""!
hostname h{s}{k}
!
! A router of the inner network {site}{k}, at level {level}.
!
interface Loopback0
 ip address {net}.1 255.255.255.255
!
{interface(0, f"the inner gateway (i{s}{k})", f"{net}.254")}ip route 0.0.0.0 0.0.0.0 {net}.253
!
end
"""
        peers = [(j, t, m) for j, (t, m, l) in enumerate(networks) if l == level and t != s]
        c = f"""!
hostname i{s}{k}
!
! The inner gateway of the inner network {site}{k}, at level {level}. It has a tunnel to each
! inner gateway of level {level} at another site.
!
""" + IKE_POLICY
        for _, t, m in peers:
            c += keyring(f"i{t}{m}", inner_ip(t, m), key(level, f"{s}{k}", f"{t}{m}"),
                         inner_ip(s, k))
        c += """! IPsec phase 2: how packets between the sites are protected.
crypto ipsec transform-set AES256-SHA256 esp-aes 256 esp-sha256-hmac
 mode tunnel
!
crypto ipsec profile INNER-VPN
 set transform-set AES256-SHA256
 set pfs group14
!
"""
        for j, t, m in peers:
            lo, hi = min(i, j), max(i, j)
            c += tunnel(inner_number(i, j), f"i{t}{m}", f"172.16.{16 * lo + hi}.{1 if i < j else 2}", inner_ip(s, k),
                        inner_ip(t, m), "INNER-VPN")
        c += interface(0, f"the outer gateway (o{s})", inner_ip(s, k))
        c += interface(1, f"the inner network (h{s}{k})", f"{net}.253")
        c += f"""! The inner network.
ip route {net}.0 255.255.255.0 {net}.254
! The other inner gateways, for the tunnels.
ip route 100.64.0.0 255.255.0.0 100.64.{number(s)}.{4 * k + 2}
"""
        for j, t, m in peers:
            c += f"""! {t.upper()}{m}, through the tunnel; never in the clear, even when it is down.
ip route 10.{number(t)}.{m}.0 255.255.255.0 Tunnel{inner_number(i, j)}
ip route 10.{number(t)}.{m}.0 255.255.255.0 Null0 250
"""
        out[f"i{s}{k}"] = c + "!\nend\n"

    for s in sites:
        others = [t for t in sites if t != s]
        c = f"""!
hostname o{s}
!
! The outer gateway of site {s.upper()}. It has a tunnel to each other site's.
!
""" + IKE_POLICY
        for t in others:
            c += keyring(f"o{t}", outer_ip(t), key("outer", s, t), outer_ip(s))
        c += """! IPsec phase 2: how packets between the sites are protected, again.
crypto ipsec transform-set AES128-SHA esp-aes esp-sha-hmac
 mode tunnel
!
crypto ipsec profile OUTER-VPN
 set transform-set AES128-SHA
 set pfs group14
!
"""
        for t in others:
            lo, hi = sorted((number(s), number(t)))
            c += tunnel(outer_number(s, t), f"o{t}", f"172.17.{16 * lo + hi}.{1 if s < t else 2}",
                        outer_ip(s), outer_ip(t), "OUTER-VPN")
        c += interface(0, "the core (core)", outer_ip(s))
        for t, k, _ in networks:
            if t == s:
                c += interface(k, f"i{s}{k}", f"100.64.{number(s)}.{4 * k + 2}")
        c += f"! Everything else goes to the core.\nip route 0.0.0.0 0.0.0.0 203.0.113.{4 * number(s) + 2}\n"
        for t in others:
            c += f"""! Site {t.upper()}'s inner gateways, through the tunnel; never to the core by the default route.
ip route 100.64.{number(t)}.0 255.255.255.0 Tunnel{outer_number(s, t)}
ip route 100.64.{number(t)}.0 255.255.255.0 Null0 250
"""
        out[f"o{s}"] = c + "!\nend\n"

    c = "!\nhostname core\n!\n! The core between the sites. It knows only the outer gateways.\n!\n"
    for n, s in enumerate(sites):
        c += interface(n, f"site {s.upper()} (o{s})", f"203.0.113.{4 * number(s) + 2}")
    out["core"] = c + "end\n"
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("networks", nargs="*", help=f"default: all ({", ".join(LEVELS)})")
    args = ap.parse_args()
    for name in args.networks or LEVELS:
        folder = NETWORKS / name / "configs"
        folder.mkdir(parents=True, exist_ok=True)
        for host, text in configs(LEVELS[name]).items():
            (folder / f"{host}.cfg").write_text(text)
        print(f"wrote {folder}")


if __name__ == "__main__":
    main()
