"""Where Batfish's exports live.

This repository's networks keep their export next to the snapshot, in
`networks/<name>/export/`, tracked in git, so that their Lean models (`Model.lean`) read it
locally. Other snapshots (Batfish's own tests and examples) are exported to
`data/batfish/<snapshot-id>/`, which is not tracked.
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BATFISH_SRC = ROOT / "external" / "batfish"
NETWORKS = ROOT / "networks"
EXPERIMENTS = ROOT / "experiments"
DATA = ROOT / "data" / "batfish"
# The folder of a network that holds its export. Not `batfish/`, which Batfish reads as part
# of the snapshot.
EXPORT = "export"


def is_network(source: Path) -> bool:
    """Whether a snapshot directory is one of this repository's networks, or a network of
    an experiment (`experiments/<name>/spec`, or `experiments/<name>/spec/<network>` or
    `experiments/<name>/spec/<group>/<network>` for an experiment with several); all keep
    their export next to them."""
    source = source.resolve()
    experiments = EXPERIMENTS.resolve()
    return source.parent == NETWORKS.resolve() or source.parent.parent == experiments \
        or (source.parent.name == "spec" and source.parent.parent.parent == experiments) \
        or (source.parent.parent.name == "spec"
            and source.parent.parent.parent.parent == experiments)


def snapshot_id(source: Path) -> str:
    """`networks/<name>` for this repository's networks; for the Batfish checkout, the path
    in it; otherwise the directory's name."""
    source = source.resolve()
    for base in (ROOT, BATFISH_SRC):
        try:
            rel = source.relative_to(base.resolve())
        except ValueError:
            continue
        if base == ROOT and rel.parts[:1] not in (("networks",), ("experiments",)):
            continue
        return str(rel)
    return source.name


def export_dir(source: Path) -> Path:
    """Where the export of a snapshot goes."""
    if is_network(source):
        return source / EXPORT
    return DATA / snapshot_id(source)


def exports() -> list[Path]:
    """Every exported snapshot: this repository's networks first, then the rest."""
    local = sorted(p.parent for p in NETWORKS.glob(f"*/{EXPORT}/viModel.json"))
    local += sorted(p.parent for p in EXPERIMENTS.glob(f"*/spec/{EXPORT}/viModel.json"))
    local += sorted(p.parent for p in EXPERIMENTS.glob(f"*/spec/*/{EXPORT}/viModel.json"))
    local += sorted(p.parent for p in EXPERIMENTS.glob(f"*/spec/*/*/{EXPORT}/viModel.json"))
    other = sorted(p.parent for p in DATA.rglob("viModel.json")) if DATA.exists() else []
    return local + other


def export_id(export: Path) -> str:
    """The snapshot id of an export directory."""
    export = export.resolve()
    if export.name == EXPORT and is_network(export.parent):
        return str(export.parent.relative_to(ROOT))
    return str(export.relative_to(DATA.resolve()))
