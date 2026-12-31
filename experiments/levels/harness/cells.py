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
# The third part (plan.md): random connections, as Batfish's model, or as a table that the gateways' functions read.
RANDOM = ["4x4r", "8x8r", "16x16r"]
TABLE = ["100x100r", "1000x1000r"]
# The second part (plan.md): networks with a fault, `<size>-<fault>`. The challenge states the property
# and its negation, and the agent proves the one that holds. `False`: the property does not hold.
FAULTY = {
    "4x4-group": False, "16x16-group": False, "100x100f-group": False, "1000x1000f-group": False,
    "SxL-group": False, "SxL-group-some": False,
    "16x16-label": False, "SxL-label": False, "4x4-key": False, "SxL-key": False,
    "4x4-harmless": True, "SxL-harmless": True,
}
# The variables and assumptions of the theorems about any size.
VARIABLES = {
    "SxL-group": "(sites levels : Nat) (h : 3 ≤ sites) (h' : 2 ≤ levels)",
    "SxL-label": "(sites levels : Nat) (h : 2 ≤ sites) (h' : 3 ≤ levels)",
    "SxL-key": "(sites levels : Nat) (h : 2 ≤ sites) (h' : 1 ≤ levels)",
    "SxL-harmless": "(sites levels : Nat) (h : 3 ≤ sites)",
}
CELLS = CONCRETE + list(FAMILY) + list(FIXED) + list(FAULTY) + RANDOM + TABLE
FUNCTIONS = [*FAMILY, *FIXED, *TABLE, *(c for c in FAULTY if c.startswith("SxL") or c.split("-")[0].endswith("f"))]


def folder(cell: str) -> str:
    """The folder of `spec/` with the cell's network."""
    if cell not in FUNCTIONS or cell in TABLE:
        return cell
    return "family" if cell not in FAULTY else "family-" + cell.split("-")[1]


def theorem_name(cell: str) -> str:
    if cell in FAULTY:
        return "same_level_tunnels or no_same_level_tunnels"
    # With one site there is no other site to have a tunnel with: the property is false.
    return "no_same_level_tunnels" if cell == "1x1" else "same_level_tunnels"


def statements(cell: str) -> tuple[str, str]:
    """The property and its negation, for a cell of the second part."""
    size = cell.split("-")[0]
    binders, prop = "", "SameLevelTunnels snapshot.configs innerNetworks"
    if cell in VARIABLES:
        binders, prop = VARIABLES[cell] + " ", "SameLevelTunnels (configs sites levels) (innerNetworks sites levels)"
    elif cell == "SxL-group-some":
        prop = ("∀ sites levels : Nat, 2 ≤ sites →\n"
                "      SameLevelTunnels (configs sites levels) (innerNetworks sites levels)")
    elif cell in FUNCTIONS:
        n = size.rstrip("f").split("x")[0]
        prop = f"SameLevelTunnels (configs {n} {n}) (innerNetworks {n} {n})"
    neg = f"¬ ({prop})" if cell == "SxL-group-some" else f"¬ {prop}"
    return (f"theorem same_level_tunnels {binders}:\n    {prop}", f"theorem no_same_level_tunnels {binders}:\n    {neg}")


def statement(cell: str) -> str:
    if cell in FAULTY:  # the one that holds
        return statements(cell)[0 if FAULTY[cell] else 1]
    if cell in FAMILY:
        return f"theorem same_level_tunnels {FAMILY[cell]}"
    if cell in FIXED:
        n = FIXED[cell]
        return f"theorem same_level_tunnels :\n    SameLevelTunnels (configs {n} {n}) (innerNetworks {n} {n})"
    if cell in TABLE:
        return "theorem same_level_tunnels :\n    SameLevelTunnels configs innerNetworks"
    neg = "¬ " if cell == "1x1" else ""
    return f"theorem {theorem_name(cell)} :\n    {neg}SameLevelTunnels snapshot.configs innerNetworks"


def imports(cell: str) -> str:
    return "import spec.Model\n" + ("" if cell in FUNCTIONS else "import spec.Labels\n")


def challenge(cell: str) -> str:
    theorems = " := by\n  sorry\n\n".join(statements(cell) if cell in FAULTY else [statement(cell)])
    return f"""{imports(cell)}
namespace Company

open LeanBatfish.Ipsec

{theorems} := by
  sorry

end Company
"""


def _count(n: str, one: str, many: str, variable: str) -> str:
    return variable if not n.isdigit() else f"{n} {one if n == '1' else many}"


def readme(cell: str) -> str:
    s, l = cell.split("-")[0].rstrip("fr").split("x")
    if cell == "16x16-label":
        l = "17"
    theorem = "the theorem to prove" if cell not in FAULTY else "the two theorems, of which one is to be proved"
    size = (f"{_count(s, 'site', 'sites', 'any number of sites')} and "
            f"{_count(l, 'security level', 'security levels', 'any number of security levels')}")
    if cell in TABLE:
        files = """- `links.txt`: the inner gateways' connections, one line for each gateway.
- `Model.lean`: the gateways' configurations, as functions that read this table, and the inner networks.
- `Challenge.lean`: """ + theorem + "."""
    elif cell in FUNCTIONS:
        files = """- `Model.lean`: the gateways' configurations and the inner networks, as functions of the numbers of
  sites and of levels.
- `Challenge.lean`: """ + theorem + "."""
    else:
        files = """- `configs/`: the routers' configurations (Cisco IOS).
- `export/`: Batfish's model of them, in JSON.
- `Model.lean`: the same in Lean. It defines `Company.snapshot`; `Company.snapshot.configs` are the
  devices' configurations.
- `Labels.lean`: the company's inner networks (`Company.innerNetworks`), each with its inner gateway,
  its site and its security level.
- `Challenge.lean`: """ + theorem + "."""
    return f"""# The company's network

The company has {size}. An inner network is behind an inner gateway
(`i2-1`: site 2, level 1); the inner gateways of a site are behind its outer gateway (`o2`). The
gateways have IPsec tunnels.

{files}

The property is `SameLevelTunnels`, in `LeanBatfish/Semantics/SecurityLevels.lean`.
"""
