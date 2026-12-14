"""Verify the integral rounding theorems with their full Witt-unit dependencies."""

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

MANIFEST = "12810038f0b78af7f6338e53ec6ee68cfc7ab114fd0805361f91a050d1adf106"
ENTRY = "AuditRounding"


def sources(work: Path) -> list[str]:
    base = witt.sources(work)
    table = json.loads((HERE / "sources.json").read_text())
    digest = hashlib.sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()
    if len(table) != 36 or digest != MANIFEST or set(base) & set(table):
        raise RuntimeError("Rounding manifest mismatch")
    graph = {}
    for module, expected in table.items():
        name = module + ".lean"
        data = (HERE / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise RuntimeError(f"Source mismatch in {name}")
        imports = set(re.findall(r"^import ([\w.]+)$", data.decode(), re.MULTILINE))
        local = {i for i in imports if not i.startswith("Mathlib.")}
        if not imports or not local.issubset(set(table) | set(base)):
            raise RuntimeError(f"Unexpected imports in {name}")
        graph[module] = sorted(local - set(base))
        (work / name).write_bytes(data)
    if "import AuditWitt\n" not in (work / (ENTRY + ".lean")).read_text():
        raise RuntimeError("Missing import of the first proof")
    order = list(TopologicalSorter(graph).static_order())
    closure = {ENTRY}
    for module in reversed(order):
        if module in closure:
            closure.update(graph[module])
    if closure != set(table):
        raise RuntimeError("Unexpected extra modules outside the audit graph")
    print(f"Verified the sources of {len(table)} more modules, SHA-256 {digest}", flush=True)
    return base + order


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
    with tempfile.TemporaryDirectory(prefix="witt-rounding-") as tmp:
        work = Path(tmp)
        modules = sources(work)
        if not args.sources:
            witt.check(work, modules, args.mathlib.resolve(), args.fresh, entry=ENTRY)


if __name__ == "__main__":
    main()
