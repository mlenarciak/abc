"""Recheck the direct derivation from its complete project sources."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST = "8022106061501aa6b451c8dfbee963427c49f75f52bd1186d4878c624b9656fd"
REQUIRED = {
    "IntegerABC.integer_abc", "IntegerABC.classicalABCInt",
    "IntegerABC.integer_abc_power", "ABCHeight.Direct.positive",
}
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)",
    re.MULTILINE,
)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def command(*args: str | Path, cwd: Path, env=None) -> str:
    proc = subprocess.run(
        args, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited with {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def relative(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def sources(build: Path) -> dict[str, set[str]]:
    manifest = (HERE / "sources.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != MANIFEST:
        raise RuntimeError("Manifest mismatch")
    files = json.loads(manifest)
    graph: dict[str, set[str]] = {}

    def add(module: str) -> None:
        if module in graph:
            return
        path = relative(module)
        src = HERE if module == 'IntegerABC' else HERE / 'Proof'
        data = (src / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != files[module]:
            raise RuntimeError("Invalid source " + module)
        dest = build / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        graph[module] = {
            m for m in IMPORT.findall(data.decode())
            if m.split(".")[0] not in {"Lean", "Mathlib", "Init", "Std"}
        }
        for dep in sorted(graph[module]):
            add(dep)

    add("IntegerABC")
    if len(graph) != 602 or graph.keys() != files.keys():
        raise RuntimeError("Incorrect import closure")
    for excluded in ("OAI.NumberTheory.ABC.Main", "OAI.NumberTheory.ABC.Effective.Main",
                     "ABCChecked", "OAIHeightBridge", "OAIClassicalBridge"):
        if excluded in graph:
            raise RuntimeError("Unexpected dependency " + excluded)
    print("Source manifest SHA256", MANIFEST)
    print("Verified 602 module sources. Neither upstream Main is imported.")
    return graph

def build_all(graph: dict[str, set[str]], build: Path, workers: int, env: dict) -> None:
    def compile_one(module: str) -> str:
        src = relative(module)
        flags = ["-DautoImplicit=false"] if module.startswith(("OAI.", "DigitTransport.")) else []
        report = command(
            "lean", "-DwarningAsError=true", *flags, "-R", ".",
            "-o", src.with_suffix(".olean"), src, cwd=build, env=env,
        )
        for name, ax in AXIOMS.findall(report):
            extra = {s.strip() for s in ax.split(",") if s.strip()} - STANDARD
            if extra:
                raise RuntimeError(f"{name} uses nonstandard axioms {extra}")
        return report

    levels = dict.fromkeys(graph, 0)
    for m in reversed(list(TopologicalSorter(graph).static_order())):
        for dep in graph[m]:
            levels[dep] = max(levels[dep], levels[m] + 1)
    schedule = TopologicalSorter(graph)
    schedule.prepare()
    ready, active, finished = [], {}, {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while schedule.is_active():
            ready.extend(schedule.get_ready())
            ready.sort(key=lambda m: (levels[m], m))
            while ready and len(active) < workers:
                module = ready.pop()
                active[pool.submit(compile_one, module)] = module
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                module = active.pop(future)
                finished[module] = future.result()
                schedule.done(module)
                if len(finished) % 50 == 0:
                    print(f"Compiled {len(finished)} of {len(graph)}", file=sys.stderr)
    report = finished["IntegerABC"]
    needed = REQUIRED
    missing = needed - {name for name, _ in AXIOMS.findall(report)}
    if missing:
        raise RuntimeError(f"Missing axiom checks {sorted(missing)}")
    print(f"Compiled {len(finished)} modules with -DwarningAsError=true")
    print(report.rstrip(), flush=True)


def replay(graph: dict[str, set[str]], build: Path, env: dict, fresh: bool) -> None:
    targets = sorted({m.split(".")[0] for m in graph})
    output = command("leanchecker", "--verbose", *targets, cwd=build, env=env)
    actual = set(re.findall(r"^replaying (\S+)$", output, re.MULTILINE))
    if actual != set(graph):
        raise RuntimeError(f"Replay mismatch {sorted(actual ^ set(graph))}")
    print(f"leanchecker replayed {len(actual)} modules against their imports", flush=True)
    if fresh:
        target = "IntegerABC"
        output = command("leanchecker", "--verbose", "--fresh", target, cwd=build, env=env)
        if f"replaying {target} with --fresh" not in output:
            raise RuntimeError(f"Missing full replay confirmation\n{output}")
        print(f"leanchecker --fresh replayed {target} and all imported declarations", flush=True)


def library(mathlib: Path) -> list[Path]:
    versions = json.loads((HERE / "versions.json").read_text())
    if versions.get("mathlib") != MATHLIB:
        raise RuntimeError("Incorrect Mathlib pin")
    packages = mathlib / '.lake/packages' if (mathlib / '.lake/packages/Cli/.git').is_dir() else mathlib.parent
    libs = []
    for name in sorted(versions):
        root = mathlib if name == "mathlib" else packages / name
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        if rev != versions[name]:
            raise RuntimeError(f"Incorrect dependency {name} at {rev}")
        lib = root / ".lake/build/lib/lean"
        if name == "mathlib" and not (lib / "Mathlib.olean").is_file():
            raise RuntimeError(f"Build {root} first")
        libs.append(lib)
    return libs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=HERE / '.lake/packages/mathlib')
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--sources", action="store_true", help="check the source manifest only")
    parser.add_argument("--keep", type=Path, help="retain the build in a new directory for the audit")
    args = parser.parse_args()
    if args.workers <= 0:
        parser.error("--workers must be positive")
    with tempfile.TemporaryDirectory(prefix="integer-abc-") as tmp:
        build = Path(tmp)
        if args.keep is not None:
            build = args.keep.resolve()
            build.mkdir()
        graph = sources(build)
        if args.sources:
            return
        libs = library(args.mathlib.resolve())
        toolchain = (HERE / "lean-toolchain").read_text().strip()
        env = dict(PATH=os.environ["PATH"], ELAN_TOOLCHAIN=toolchain, LEAN_NUM_THREADS="2",
                   LEAN_PATH=os.pathsep.join(map(str, [build, *libs])))
        version = command("lean", "--version", cwd=build, env=env).strip()
        if LEAN not in version or "version 4.34.1," not in version:
            raise RuntimeError(f"Incorrect Lean build {version}")
        print(version)
        print(f"openai/math {OAI}")
        print(f"mathlib4 {MATHLIB}", flush=True)
        build_all(graph, build, args.workers, env)
        env["LEAN_NUM_THREADS"] = str(min(3, args.workers))
        replay(graph, build, env, args.fresh)


if __name__ == "__main__":
    main()
