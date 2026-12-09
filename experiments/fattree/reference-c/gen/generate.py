"""Generate the reference proofs of R and RF of group C, for one policy and size.

    python3 generate.py K [--policy POLICY]
    python3 generate.py --all

writes `../<policy>/K<K>/`: `Defs.lean` (the origin's configuration as a literal term, the
roles of the routers, the interfaces and the good routes of each role, the table of the links)
and `Reach.lean` (the verification conditions, the checks and the theorems); `--all` does so
for every policy at 4, 12 and 20 pods and for `guarded` and `plain` at 40, and writes the root
module of each policy and size. The
hostnames, in the model's order, are read from the Lean model (`topology.py`).

The proof is the same for every policy and size (`../Proof.lean`, `../Table.lean`). What
differs is written here:

* **Interfaces.** Under `guarded`, `open` and `irregular` a role's routes have an AS path that
  a regular expression describes and carry the community `DOWN` or not (`Tagged`); every route
  is good. Under `plain` nothing is dropped, so a role's interface has every longer path too:
  its routes have the role's distance to `edge0_0` in ASes and an AS path that the regular
  expression describes, or are longer (`Ranked`); the good routes are the shortest
  (`Shortest`), and a verification condition says that they win selection.
* **AS paths.** The regular expressions follow the AS numbers `experiments/fattree/generate.py`
  assigns: under `irregular`, with the legacy AS numbers of some pods and the repetitions of
  the drained routers.

The roles and the CB-edges are the same everywhere: `edge0_0` (the origin), the aggregation
routers of pod 0, the other edge routers of pod 0, the cores, and the aggregation and the edge
routers of the other pods; the CB-edges go from `edge0_0` to the aggregation routers of pod 0,
from them to the cores and the other edge routers of pod 0, from the cores to the aggregation
routers of the other pods, and from those to their edge routers.
"""

import argparse
import re
import sys
from pathlib import Path

from topology import topology

HERE = Path(__file__).resolve().parent
LIB = "experiments.fattree.«reference-c»"
sys.path.insert(0, str(HERE.parents[1]))
import generate as fabric  # noqa: E402  (experiments/fattree/generate.py)

POLICIES = fabric.POLICIES
SIZES = (4, 12, 20)
# The sizes of each policy's fat trees: 40 pods under `guarded` and `plain` too.
POLICY_SIZES = {p: SIZES + ((40,) if p in ("guarded", "plain") else ()) for p in POLICIES}
ORIGIN_AS = fabric.asn("edge", 0, 0)


def role(host):
    m = re.fullmatch(r"core(\d+)", host)
    if m:
        return ("core", None, int(m.group(1)))
    m = re.fullmatch(r"(aggr|edge)(\d+)_(\d+)", host)
    assert m, host
    return (m.group(1), int(m.group(2)), int(m.group(3)))


def iface(host):
    t, p, x = role(host)
    if t == "core":
        return "Core"
    if t == "aggr":
        return "Aggr0" if p == 0 else "AggrOther"
    if p == 0:
        return "Origin" if x == 0 else "Edge0"
    return "EdgeOther"


def digits(lo, hi):
    return f"[{lo}-{hi}]" if hi > lo else str(lo)


def regexes(k, policy):
    """The AS paths of each role's routes: (regex, whether they carry DOWN, distance)."""
    h = k // 2
    assert k <= 99
    nodes, order, _ = fabric.build(k, policy)
    # The varying last digits of an aggregation router's index (`i < h`) and of a core's
    # (`c < h²`). Up to 10 aggregation routers per pod (20 pods), these are the patterns the
    # references at 4, 12 and 20 pods were written with; beyond, the index has two digits and
    # a core's three. Like those, they may describe more ASes than exist.
    if h <= 10:
        idx0, idx, core = digits(0, h - 1), "0[0-9]", "42001000[0-9][0-9]"
    else:
        idx0 = idx = f"{digits(0, (h - 1) // 10)}[0-9]"
        core = f"4200100{digits(0, (h * h - 1) // 100)}[0-9][0-9]"
    # What an aggregation router of pod 0 puts in front: its AS, once or as often as a
    # drained router repeats it.
    drained0 = {host: fabric.prepends(policy, host, nd) for host, nd in nodes.items()
                if nd["role"] == "aggr" and nd["pod"] == 0}
    plain0 = f"420000010{idx0}" if h <= 10 else f"42000001{idx0}"
    alts0 = [plain0] + [" ".join([str(nodes[host]["asn"])] * (n + 1))
                        for host, n in sorted(drained0.items()) if n]
    a0 = alts0[0] if len(alts0) == 1 else "(" + "|".join(alts0) + ")"
    # An aggregation router of another pod: its AS, regular or legacy, as often as a drained
    # one of that kind repeats it. One alternative for each kind and number of repetitions.
    others = [nd for nd in nodes.values() if nd["role"] == "aggr" and nd["pod"] != 0]
    kinds = {}
    for nd in others:
        pattern = "64[6-9]0[0-9]" if fabric.legacy(policy, nd["pod"]) else f"42000[0-9][0-9]1{idx}"
        n = 1 + fabric.prepends(policy, f"aggr{nd['pod']}_{nd['idx']}", nd)
        kinds.setdefault(pattern, set()).add(n)
    alts = [" ".join([pattern] * n) for pattern in sorted(kinds) for n in sorted(kinds[pattern])]
    aggr = alts[0] if len(alts) == 1 else "(" + "|".join(alts) + ")"
    origin = str(ORIGIN_AS)
    return {
        "Aggr0": (f"^{origin}$", "false", 1),
        "Edge0": (f"^{a0} {origin}$", "true", 2),
        "Core": (f"^{a0} {origin}$", "false", 2),
        "AggrOther": (f"^{core} {a0} {origin}$", "true", 3),
        "EdgeOther": (f"^{aggr} {core} {a0} {origin}$", "true", 4),
    }


ROLE = {"Origin": "origin", "Aggr0": "aggr0", "Edge0": "edge0", "Core": "core",
        "AggrOther": "aggrOther", "EdgeOther": "edgeOther"}

DOCS = {
    "Aggr0": "an aggregation router of pod 0: from `edge0_0`",
    "Edge0": "the other edge routers of pod 0: through an aggregation router of pod 0",
    "Core": "a core: through an aggregation router of pod 0",
    "AggrOther": "an aggregation router of the other pods: through a core",
    "EdgeOther": "an edge router of the other pods: through an aggregation router of its pod",
}

ABOUT = {
    "plain": "no routing policy: a router's interface has every longer path too, and the "
             "shortest routes win selection",
    "guarded": "routes are tagged when they go down, and every route of an interface is good",
    "open": "the policy `guarded`, and peers outside the network that may announce anything",
    "irregular": "the policy `guarded` with legacy AS numbers, several drained routers and "
                 "absent links",
}


def generate(k, policy):
    h = k // 2
    hosts = topology(k)["hosts"]
    o = hosts.index("edge0_0")
    F = [iface(x) for x in hosts]
    K, Pol = f"K{k}", policy.capitalize()
    ns = f"FatTree.{Pol}.{K}"
    out = HERE.parent / policy / K
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.lean"):
        f.unlink()
    plain = policy == "plain"
    opened = policy == "open"
    setting = "Open" if opened else "Quiet"
    usable = "usable_open" if opened else "usable_quiet"

    # Contiguous ranges of roles, for `roleOf` (the origin apart).
    ranges = []
    for i, f in enumerate(F):
        if i == o:
            continue
        if ranges and ranges[-1][1] == f:
            ranges[-1][0] = i + 1
        else:
            assert f not in [r[1] for r in ranges], f"{f} is not contiguous"
            ranges.append([i + 1, f])
    role_of = f".{ROLE[ranges[-1][1]]}"
    for hi, f in reversed(ranges[:-1]):
        role_of = f"if i < {hi} then .{ROLE[f]} else {role_of}"
    R = regexes(k, policy)

    d = [f"""import experiments.fattree.spec.{policy}.k{k}.Model
import {LIB}.Table

/-!
# Definitions of the reference proofs of group C ({k} pods, policy `{policy}`)

Generated by `gen/generate.py {k} --policy {policy}`. The role of each router, the interfaces
and the good routes of each role (`shape`), the table of the links (`links`), and the
configuration, BGP process and redistribution policy of the origin as literal terms.

The policy: {ABOUT[policy]}.
-/

namespace {ns}.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree.ReferenceC

set_option maxRecDepth 100000

/-- The origin, `edge0_0`. -/
abbrev o : Nat := {o}

-- The configuration of the origin, written out as a term for the verification condition of
-- its redistribution; its BGP process and its redistribution policy (its `network`
-- statements) are read off it.
literal_def cfgO : Configuration := snapshot.configs[{o}]!
theorem cfgO_eq : cfgO = snapshot.configs[{o}]! := rfl
literal_def procO : BgpProcess := (cfgO.vrfs.filterMap (·.2.bgpProcess))[0]!
literal_def polRedistO : RoutingPolicy :=
  (cfgO.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

/-! ## Interfaces -/
"""]
    w = d.append
    for f, (rx, _, _) in R.items():
        w(f"/-- The AS paths of the routes of {DOCS[f]}. -/")
        w(f'def re{f} : Regex := re% "{rx}"')
        w("")
    w("/-- The AS paths of each role's routes (the origin's are its own). -/")
    w("def reOf : Role → Regex")
    w("  | .origin => reAggr0")
    for f in R:
        w(f"  | .{ROLE[f]} => re{f}")
    w("")
    if plain:
        w("/-- The distance of each role to `edge0_0`: the ASes of its shortest paths. -/")
        w("def distOf : Role → Nat")
        w("  | .origin => 0")
        for f, (_, _, n) in R.items():
            w(f"  | .{ROLE[f]} => {n}")
        w("")
        shape = (f"{{ o := o, role := roleOf, I := fun r => Ranked {ORIGIN_AS} (reOf r) (distOf r),\n"
                 "    G := fun r => Shortest (distOf r) }")
        about = ("/-- The roles; the interfaces: paths from `edge0_0`, the shortest of the "
                 "role or longer ones;\nthe good routes: the shortest. -/")
    else:
        w("/-- Whether the routes of a role carry `DOWN`: those that went down a tier. -/")
        w("def downOf : Role → Bool")
        w("  | .origin => false")
        for f, (_, dn, _) in R.items():
            w(f"  | .{ROLE[f]} => {dn}")
        w("")
        shape = ("{ o := o, role := roleOf, I := fun r => Tagged (reOf r) (downOf r),\n"
                 "    G := fun _ => Any }")
        about = ("/-- The roles; the interfaces: the AS paths of the role, with `DOWN` or "
                 "not; every route is\ngood. -/")
    w(f"""/-- The role of each router. -/
def roleOf (i : Nat) : Role :=
  if i = o then .origin else {role_of}

{about}
def shape : Shape :=
  {shape}

/-- The interfaces. -/
abbrev P : Nat → Route → Prop := shape.P

/-- The good routes. -/
abbrev Gd : Nat → Route → Prop := shape.Gd

/-- The links, each with the roles of its two routers. -/
def links : LinkTable Label := fatTable network snapshot shape

end {ns}.ReferenceC
""")
    (out / "Defs.lean").write_text("\n".join(d))

    defs = "shape, reOf, distOf" if plain else "shape, reOf, downOf"
    if plain:
        dom = f"""/-- At every role, a shortest route beats every other route of the interface. -/
theorem dom : ∀ r, Dominates (fun c => ifaceR shape r c ∧ c.network = dst) (goodR shape r) := by
  intro r
  cases r
  case origin => exact dominates_all fun _ _ => trivial
  all_goals dominates_vc [shape, distOf, ifaceR, goodR, Learned, Good, Ranked, Shortest]
"""
    else:
        dom = f"""/-- Every route of an interface is good, so nothing is asked of selection. -/
theorem dom : ∀ r, Dominates (fun c => ifaceR shape r c ∧ c.network = dst) (goodR shape r) :=
  dominates_any fun _ => rfl
"""
    if opened:
        req, reqf = "ReachOrigin", "ReachOriginDespiteFailures"
        own = f"""
/-- The AS paths of every role end with the AS of `edge0_0`: an inclusion of regular
expressions, decided in Lean (`regular`). -/
theorem own : ∀ r, r ≠ .origin → ∀ a x, shape.I r a x → originRe.find a.asPath.render = true := by
  intro r hr a x h
  cases r <;> first
    | exact absurd rfl hr
    | (simp only [shape, reOf, Tagged] at h
       add_path_facts
       regular)
"""
        r_proof = "reach_origin_of_checks checks (usable_open network) facts.2.2.2.1 (fromOrigin_of own)"
        rf_proof = (f"reach_origin_despite_failures_of_checks checks (usable_open network) {h - 1} "
                    f"facts.2.2.2.2\n    (fromOrigin_of own) F hF hk")
        r_doc = "every router reaches the destination by a route of `edge0_0`, whatever comes from outside"
        rf_doc = (f"every edge router does when any {h - 1} links fail, and no router takes a "
                  "route for the\ndestination that `edge0_0` did not originate")
    else:
        req, reqf = "Reach", "ReachDespiteFailures"
        own = ""
        r_proof = f"reach_of_checks checks ({usable} network) facts.2.2.2.1"
        rf_proof = (f"reach_despite_failures_of_checks checks ({usable} network) {h - 1} "
                    f"facts.2.2.2.2 F hF hk")
        r_doc = "every router reaches the destination"
        rf_doc = f"every edge router reaches the destination when any {h - 1} links fail"

    (out / "Reach.lean").write_text(f"""import {LIB}.{policy}.{K}.Defs
import experiments.fattree.spec.Properties.{req}
import experiments.fattree.spec.Properties.{reqf}

/-!
# Reference proofs of R and RF of group C ({k} pods, policy `{policy}`)

Generated by `gen/generate.py {k} --policy {policy}`. R (`reach`) and RF
(`reach_despite_failures`, any {h - 1} links fail), by the CB-graph of `Proof.lean` on the
symbolic interfaces `P` and the good routes `Gd`:

* the conditions on the routes of the interfaces are the verification conditions of the links
  (`links_ok`: one per class of links, proved by the SMT solver), of the redistribution at the
  origin (`orig`) and of selection (`dom`);
* the facts that do not mention routes are decided by one `native_decide` (`allChecks`): that
  every link is of one of the classes, the Boolean checks (`tableCheck`: the network, the
  origin, the conditions of `step_blockP`, the sessions with peers outside the network, and the
  bridge from the network to the snapshot), the BGP process of the origin, and the chains of
  the CB-graph: one to every router, and {h} link-disjoint ones to every edge router.
-/

namespace {ns}.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree.ReferenceC LeanBatfish.Smt Std.WP

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option experimental.vcgen true

/-- Redistribution at the origin turns its connected route into its BGP route. -/
theorem orig : ∀ r, OriginConnected r →
    ⦃True⦄ Bgp.redistribute cfgO procO polRedistO .redistribute r
    ⦃fun o => ∀ z, o = some z → OriginBgp z; fun _ => True⦄ := by
  iface_vc [OriginConnected, OriginBgp] unfolding [Bgp.redistribute, Bgp.fromMainRib, polRedistO]

-- The verification conditions of every link, given that every link is of one of the classes
-- (`links_ok.classes`), which `allChecks` decides.
set_option smt.classes.check false in
fat_links links_ok : links unfolding [{defs}]

{dom}{own}
/-- The checks that do not mention routes, decided at once. -/
def allChecks : Bool :=
  links.covered links_ok.classes && tableCheck network snapshot shape &&
  network.routers[o]!.bgp == some procO &&
  certsOk network (edgesOf network shape) (allTargets network) 0 &&
  certsOk network (edgesOf network shape) (edgeTargets network) {h - 1}

theorem allChecks_ok : allChecks = true := by native_decide

theorem facts : links.covered links_ok.classes = true ∧ tableCheck network snapshot shape = true ∧
    network.routers[o]!.bgp = some procO ∧
    certsOk network (edgesOf network shape) (allTargets network) 0 = true ∧
    certsOk network (edgesOf network shape) (edgeTargets network) {h - 1} = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- What the origin redistributes is its BGP route. -/
theorem redist : ∀ name mech, (name, mech) ∈ bgpOrigination cfgO procO →
    ∀ pol, name.bind cfgO.routingPolicies.find? = some pol →
    ∀ x, OriginConnected x →
      FitsOptP block OriginBgp (Bgp.redistribute cfgO procO pol mech x) := by
  intro name mech hmem pol hpol x hx
  have hb : bgpOrigination cfgO procO =
      [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)] := rfl
  rw [hb] at hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hp : cfgO.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
        some polRedistO := rfl
    simp only [Option.bind_some, hp, Option.some.injEq] at hpol
    subst hpol
    exact fitsOptP_of_triple (orig x hx)
  · simp at hpol

theorem checks : Checks network P Gd (edgesOf network shape) :=
  checks_of_links (fun i => config_mem_of_ofSnapshot snapshot (m := fun _ => true) i) facts.2.1
    (links_ok facts.1) dom cfgO_eq facts.2.2.1 redist

/-- **R**: {r_doc}. -/
theorem reach :
    network.system.EventuallyStable ({setting} network) network.init
      ({req}.Requirement network) :=
  {r_proof}

/-- **RF**: {rf_doc}. -/
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ {h - 1}) :
    network.system.EventuallyStableExcept (bothWays network F) ({setting} network) network.init
      ({reqf}.Requirement network) :=
  {rf_proof}

end {ns}.ReferenceC
""")
    print(f"{policy}, {K}: {len(hosts)} routers, origin {o}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("k", type=int, nargs="?")
    ap.add_argument("--policy", choices=POLICIES, default="guarded")
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()
    if not args.all:
        generate(args.k, args.policy)
        return
    for policy in POLICIES:
        for k in POLICY_SIZES[policy]:
            generate(k, policy)
            (HERE.parent / policy / f"K{k}.lean").write_text(
                f"import {LIB}.{policy}.K{k}.Reach\n")


if __name__ == "__main__":
    main()
