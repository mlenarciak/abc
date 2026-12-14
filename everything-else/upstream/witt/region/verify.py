"""Verify the complete degree region for inverse Witt units and the scalar lemmas."""

from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as witt

MANIFEST = "e098c9dd55cac7c2733ecb7b7c18392f3590dd44424dbfcdd6f05be505580eec"
ENTRY = "AuditScalar"


def sources(work: Path) -> list[str]:
    table = json.loads((HERE / "sources.json").read_text())
    digest = hashlib.sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()
    if len(table) != 192 or digest != MANIFEST:
        raise RuntimeError("Source manifest mismatch")
    graph = {}
    for module, expected in table.items():
        name = module + ".lean"
        candidates = [path for folder in (HERE.parent, HERE.parent / "rounding", HERE / "lean")
                      if (path := folder / name).is_file()]
        if len(candidates) != 1:
            raise RuntimeError(f"Expected one source for {name}")
        data = candidates[0].read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise RuntimeError(f"Source mismatch in {name}")
        imports = set(re.findall(r"^import ([\w.]+)$", data.decode(), re.MULTILINE))
        local = {i for i in imports if not i.startswith("Mathlib.")}
        if not imports or not local.issubset(table):
            raise RuntimeError(f"Unexpected imports in {name}")
        graph[module] = sorted(local)
        (work / name).write_bytes(data)
    closure = {ENTRY}
    for module in reversed(list(TopologicalSorter(graph).static_order())):
        if module in closure:
            closure.update(graph[module])
    if closure != set(table):
        raise RuntimeError("The manifest must be the transitive closure of AuditScalar")
    print(f"Verified the sources of {len(table)} modules, SHA-256 {digest}", flush=True)
    return list(TopologicalSorter(graph).static_order())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="check the source manifest only")
    parser.add_argument("--mathlib", type=Path, help="pinned Mathlib checkout with its cache")
    parser.add_argument("--fresh", action="store_true", help="also replay from the empty environment")
    args = parser.parse_args()
    if args.sources and args.fresh:
        parser.error("--fresh cannot be used with --sources")
    if not args.sources and args.mathlib is None:
        parser.error("--mathlib is required for compilation")
    with tempfile.TemporaryDirectory(prefix="witt-region-") as tmp:
        work = Path(tmp)
        modules = sources(work)
        if not args.sources:
            witt.check(work, modules, args.mathlib.resolve(), args.fresh, entry=ENTRY)


if __name__ == "__main__":
    main()
