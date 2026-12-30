"""The cells of the experiment: how many sites and levels, and the theorem to prove."""

CONCRETE = ["1x1", "2x1", "2x2", "4x4", "8x8", "16x16"]
# The number of sites and of levels: a number, or a variable.
FAMILY = {
    "2xL": "(levels : Nat) :\n    SameLevelTunnels (configs 2 levels) (innerNetworks 2 levels)",
    "Sx1": "(sites : Nat) (h : 2 ≤ sites) :\n    SameLevelTunnels (configs sites 1) (innerNetworks sites 1)",
    "SxL": "(sites levels : Nat) (h : 2 ≤ sites) :\n"
           "    SameLevelTunnels (configs sites levels) (innerNetworks sites levels)",
}
# The same functions at a given size (an amendment, see plan.md).
FIXED = {f"{n}x{n}f": n for n in (16, 100, 1000)}
CELLS = CONCRETE + list(FAMILY) + list(FIXED)
FUNCTIONS = [*FAMILY, *FIXED]


def theorem_name(cell: str) -> str:
    # With one site there is no other site to have a tunnel with: the property is false.
    return "no_same_level_tunnels" if cell == "1x1" else "same_level_tunnels"


def statement(cell: str) -> str:
    if cell in FAMILY:
        return f"theorem same_level_tunnels {FAMILY[cell]}"
    if cell in FIXED:
        n = FIXED[cell]
        return f"theorem same_level_tunnels :\n    SameLevelTunnels (configs {n} {n}) (innerNetworks {n} {n})"
    neg = "¬ " if cell == "1x1" else ""
    return f"theorem {theorem_name(cell)} :\n    {neg}SameLevelTunnels snapshot.configs innerNetworks"


def imports(cell: str) -> str:
    return "import spec.Model\n" + ("" if cell in FUNCTIONS else "import spec.Labels\n")


def challenge(cell: str) -> str:
    return f"""{imports(cell)}
namespace Company

open LeanBatfish.Ipsec

{statement(cell)} := by
  sorry

end Company
"""


def _count(n: str, one: str, many: str, variable: str) -> str:
    return variable if not n.isdigit() else f"{n} {one if n == '1' else many}"


def readme(cell: str) -> str:
    s, l = cell.rstrip("f").split("x")
    size = (f"{_count(s, 'site', 'sites', 'any number of sites')} and "
            f"{_count(l, 'security level', 'security levels', 'any number of security levels')}")
    if cell in FUNCTIONS:
        files = """- `Model.lean`: the gateways' configurations and the inner networks, as functions of the numbers of
  sites and of levels.
- `Challenge.lean`: the theorem to prove."""
    else:
        files = """- `configs/`: the routers' configurations (Cisco IOS).
- `export/`: Batfish's model of them, in JSON.
- `Model.lean`: the same in Lean. It defines `Company.snapshot`; `Company.snapshot.configs` are the
  devices' configurations.
- `Labels.lean`: the company's inner networks (`Company.innerNetworks`), each with its inner gateway,
  its site and its security level.
- `Challenge.lean`: the theorem to prove."""
    return f"""# The company's network

The company has {size}. An inner network is behind an inner gateway
(`i2-1`: site 2, level 1); the inner gateways of a site are behind its outer gateway (`o2`). The
gateways have IPsec tunnels.

{files}

The property is `SameLevelTunnels`, in `LeanBatfish/Semantics/SecurityLevels.lean`.
"""
