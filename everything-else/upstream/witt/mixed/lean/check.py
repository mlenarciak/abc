"""Verify the mixed degrees and the exchange theorem with a clean temporary build."""

from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
MANIFEST = "441b87b8646a1bfa7ff683b511c1c0632dea96f38b9920c78e26db6255815324"
ENTRY = "WittExchangePrice"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def command(*args: str | Path, cwd: Path, env=None) -> str:
    proc = subprocess.run(
        args, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited with {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def pin(path: Path, commit: str) -> Path:
    head = command("git", "rev-parse", "HEAD", cwd=path).strip()
    if head != commit:
        raise RuntimeError(f"Expected {commit} at {path}, got {head}")
    if command("git", "status", "--porcelain", "--untracked-files=no", cwd=path).strip():
        raise RuntimeError(f"Tracked changes in {path}")
    return path / ".lake/build/lib/lean"


def libraries(root: Path) -> list[Path]:
    lib = pin(root, MATHLIB)
    if not (lib / "Mathlib.olean").is_file():
        raise RuntimeError("Run lake exe cache get in the Mathlib checkout")
    deps = json.loads((root / "lake-manifest.json").read_text())["packages"]
    return [lib] + [pin(root / ".lake/packages" / d["name"], d["rev"]) for d in deps]


def sources(work: Path) -> list[str]:
    table = json.loads((HERE / "sources.json").read_text())
    digest = hashlib.sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()
    if len(table) != 28 or digest != MANIFEST:
        raise RuntimeError("Source manifest mismatch")
    graph = {}
    for module, expected in table.items():
        name = module + ".lean"
        base = HERE if module.startswith(("InverseWittMixed", "WittFine", "WittExchange")) else HERE.parents[1] / "frontier/lean"
        data = (base / name).read_bytes()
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
        raise RuntimeError("The manifest must be the transitive closure of WittExchangePrice")
    print(f"Verified the sources of {len(table)} modules, SHA-256 {digest}", flush=True)
    return list(TopologicalSorter(graph).static_order())


def audit(report: str, work: Path, entry: str = ENTRY) -> None:
    requested = re.findall(r"^#print axioms (\S+)$",
                           (work / (entry + ".lean")).read_text(), re.MULTILINE)
    found = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.MULTILINE)
    if len(requested) != {ENTRY:8, "WittFineSharp":10, "InverseWittMixedSharp":11, "InverseWittFrontier":13}[entry] or [name for name, _ in found] != requested:
        raise RuntimeError(f"Axiom report mismatch\n{report}")
    for name, line in found:
        if {a.strip() for a in line.split(",")} - STANDARD:
            raise RuntimeError(f"Nonstandard axioms for {name}: {line}")
    print(report.rstrip(), flush=True)


def check(work: Path, modules: list[str], mathlib: Path, fresh: bool,
          entry: str = ENTRY) -> None:
    paths = [work, *libraries(mathlib)]
    toolchain = (HERE / "lean-toolchain").read_text().strip()
    if toolchain != (mathlib / "lean-toolchain").read_text().strip():
        raise RuntimeError("Lean toolchain mismatch")
    env = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=toolchain,
               LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(*cmd: str) -> str:
        return command(*cmd, cwd=work, env=env)

    version = run("lean", "--version").strip()
    if "version 4.34.1," not in version or LEAN not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    print(version)
    print(f"Mathlib {MATHLIB}", flush=True)
    for name in modules:
        out = run("lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false",
                  "-o", name + ".olean", name + ".lean")
        if name in {ENTRY, entry, "WittFineSharp", "InverseWittFrontier", "InverseWittMixedSharp"}:
            audit(out, work, name)
        elif out.strip():
            raise RuntimeError(f"Unexpected output in {name}\n{out}")
    print(f"Compiled {len(modules)} modules with warnings as errors", flush=True)
    log = run("leanchecker", "--verbose", *modules)
    replayed = re.findall(r"^replaying (\S+)$", log, re.MULTILINE)
    if sorted(replayed) != sorted(modules):
        raise RuntimeError(f"Incomplete kernel replay\n{log}")
    print(f"leanchecker replayed {len(modules)} modules against their imports", flush=True)
    if fresh:
        log = run("leanchecker", "--verbose", "--fresh", entry)
        if f"replaying {entry} with --fresh" not in log:
            raise RuntimeError(f"Missing full replay confirmation\n{log}")
        print(f"leanchecker --fresh replayed {entry} and its imports", flush=True)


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
    with tempfile.TemporaryDirectory(prefix="witt-") as tmp:
        work = Path(tmp)
        modules = sources(work)
        if not args.sources:
            check(work, modules, args.mathlib.resolve(), args.fresh)


if __name__ == "__main__":
    main()
