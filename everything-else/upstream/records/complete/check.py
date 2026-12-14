"""Verify the additional uniqueness and tie results in an isolated build."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import verify as v

T = "OAI.NumberTheory.Transcendence."
FOUR = T + "Exponential.FourExponentials"
FIBER = T + "Geo.Katz.Fiber"
OMEGA = T + "Deep.Absolute.PPOmegaAction"
PROJECTIVE = T + "Deep.Absolute.PPProjective"
ENTRY = "ABCRecordsFull"
UPSTREAM = "b15675c7129460733907956e25991cd2749828aad43884ada6c65ccfe4486dd4"
ADAPTED = "99637dc1a0a4895f3f8ede401e43223ca3c9954e4487b1b3df47d57291c94136"
COMBINED = "77ebd6b03bc1226ed0dfca70753cd320db9a48a0742d12e7bc02ce5c03e07d1e"
THEOREMS = {"ABCHeight.Direct.Records." + name for name in
            ("four", "prescribed", "quality_winner", "equal_quality", "tie", "inverse")}


def digest(data: dict[str, bytes]) -> str:
    table = {k: hashlib.sha256(body).hexdigest() for k, body in data.items()}
    return hashlib.sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()


def adjust(data: dict[str, bytes]) -> None:
    """Only modify seven in-memory copies after checking the whole source graph."""
    # The proof of one private lemma uses smaller definitional equalities.
    s = data[FIBER].decode()
    before = s.index("set_option maxHeartbeats 800000 in")
    after = s.index("attribute [local irreducible] compare betti toHol")
    bridge = (HERE / "KatzBridge.inc").read_bytes().decode()
    data[FIBER] = (s[:before] + bridge + "\n" + s[after:]).encode()

    # Omit trunc_preserves, snTruncate_zero, and the latter's private helper.
    # No declaration in the rest of the graph uses them.
    s = data[OMEGA].decode()
    a = s.index("set_option maxHeartbeats 4000000 in")
    b = s.index("lemma basic_preserves")
    c = s.index("private lemma rg_toTrunc_cut")
    d = s.index("lemma snBasic_qiso")
    data[OMEGA] = (s[:a] + s[b:c] + s[d:]).encode()

    # Keep openView unchanged. Split the proof of openView_snJ via HEq.
    s = data[PROJECTIVE].decode()
    before = s.index("set_option maxHeartbeats 1200000 in\nlemma openView_snJ")
    after = s.index("attribute [local irreducible] DiffSpace.derived")
    proof = (HERE / "ProjectiveBridge.inc").read_bytes().decode()
    data[PROJECTIVE] = (s[:before] + proof + "\n" + s[after:]).encode()

    # Replacement intervals in the pinned originals, indexed from zero.
    # The complete adapted graph is checked before any compilation.
    for name, lo, hi, file in [
        ("Deep.Relative.Reflect", 35, 75, "ReflectBridge.inc"),
        ("Deep.Frob.RelayEval", 400, 408, "RelayBridge.inc"),
        ("Geo.Deligne.MixedLog", 126, 181, "MixedLogBridge.inc"),
        ("Deep.Absolute.UnitComparison", 217, 227, "UnitBridge.inc"),
    ]:
        lines = data[T + name].splitlines(keepends=True)
        proof = (HERE / file).read_bytes()
        data[T + name] = b"".join(lines[:lo] + [proof] + lines[hi:])


def sources(upstream: Path, build: Path) -> dict[str, set[str]]:
    records = v.sources(upstream, build, records=True)
    data = {}
    graph = {}

    def add(module: str) -> None:
        if module in graph:
            return
        body = (upstream / v.relative(module)).read_bytes()
        deps = set(v.IMPORT.findall(body.decode()))
        if {m.split(".")[0] for m in deps} - {"OAI", "Lean", "Mathlib"}:
            raise RuntimeError(f"Unexpected dependency in {module}")
        data[module] = body
        graph[module] = {m for m in deps if m.startswith("OAI.")}
        for dep in sorted(graph[module]):
            add(dep)

    add(FOUR)
    if len(graph) != 4807 or digest(data) != UPSTREAM:
        raise RuntimeError("The four exponentials source graph has changed")
    print("Four exponentials before the seven adaptations", UPSTREAM)
    adjust(data)
    if hashlib.sha256((HERE / "ReplayModules.lean").read_bytes()).hexdigest() != (
            "d312b389873b2c847311c200a342c7b4f153f71ef4590731882e3504614b4fce"):
        raise RuntimeError("The kernel replay helper has changed")
    if digest(data) != ADAPTED:
        raise RuntimeError("Incorrect adaptation")
    print("Four exponentials after the seven adaptations", ADAPTED)
    if len(records.keys() & graph.keys()) != 176:
        raise RuntimeError("Unexpected overlap between dependencies")
    for m, dependencies in records.items():
        src = (build / v.relative(m)).read_bytes()
        if m in graph and (src != data[m] or dependencies != graph[m]):
            raise RuntimeError(f"Source or import mismatch in {m}")
        data[m] = src
    graph.update(records)
    data[ENTRY] = (HERE / v.relative(ENTRY)).read_bytes()
    graph[ENTRY] = {"ABCRecords", FOUR}

    # The two standalone proofs import some identical declaration names
    # via different paths. Use the versions already in the larger proof.
    box = "OAI.NumberTheory.ABC.Transport.BoxBoundary"
    hermite = "OAI.NumberTheory.ABC.Transport.HermiteMatrix"
    for m, old, new in [
        (box, T + "AGL.Tile", T + "Shared.AGL.Tile"),
        (hermite, T + "Hermite", T + "Exponential.ME.Hermite"),
    ]:
        src = build / v.relative(m)
        body = src.read_bytes()
        line = f"import {old}\n".encode()
        if body.count(line) != 1 or old not in graph[m] or new not in graph:
            raise RuntimeError(f"Incorrect import replacement in {m}")
        data[m] = body.replace(line, f"import {new}\n".encode())
        src.write_bytes(data[m])
        graph[m] = graph[m] - {old} | {new}
    for old in (T + "AGL.Tile", T + "AGL.Basic", T + "Hermite"):
        if any(old in dependencies for dependencies in graph.values()):
            raise RuntimeError(f"Unexpected remaining importer of {old}")
        del graph[old], data[old]
        (build / v.relative(old)).unlink()
    if len(graph) != 5288 or digest(data) != COMBINED:
        raise RuntimeError("Combined source graph has changed")
    for m in data.keys() - records.keys():
        dest = build / v.relative(m)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data[m])
    print("Combined graph of 5288 modules", COMBINED, flush=True)
    return graph


def check_entry(build: Path, env: dict) -> None:
    src = v.relative(ENTRY)
    report = v.command("lean", "-DwarningAsError=true", "-DautoImplicit=false", "-R", ".",
                       "-o", src.with_suffix(".olean"), src, cwd=build, env=env)
    results = v.AXIOMS.findall(report)
    if {n for n, _ in results} != THEOREMS or len(results) != len(THEOREMS):
        raise RuntimeError(f"Unexpected axiom reports\n{report}")
    for name, axioms in results:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - v.STANDARD
        if extra:
            raise RuntimeError(f"{name} uses nonstandard axioms {extra}")
    print(report.rstrip(), flush=True)


def replay_modules(modules: list[str], build: Path, env: dict) -> None:
    """Replay the full target, observing Lean's module boundaries in its imports."""
    if not modules or any(not name.startswith("OAI.") for name in modules):
        raise ValueError("Expected modules from openai/math")
    out = v.command("lean", "-DwarningAsError=true", "-j1", "--run",
                    HERE / "ReplayModules.lean", *modules, cwd=build, env=env)
    actual = [line.removeprefix("Replayed ") for line in out.splitlines()
              if line.startswith("Replayed ")]
    if actual != modules:
        raise RuntimeError(f"Kernel replay mismatch\n{out}")


def replay(graph: dict[str, set[str]], build: Path, env: dict) -> None:
    local = {m: g for m, g in graph.items() if not m.startswith("OAI.")}
    modules = sorted(graph.keys() - local.keys())
    if len(local) != 141 or len(modules) != 5147:
        raise RuntimeError("Unexpected module counts")
    v.replay(local, build, env, False)
    for i in range(0, len(modules), 32):
        group = modules[i:i+32]
        replay_modules(group, build, env)
        print(f"Kernel replayed {i+len(group)} of {len(modules)} OAI modules", flush=True)


def fresh(build: Path, env: dict) -> None:
    out = v.command("leanchecker", "--verbose", "--fresh", ENTRY, cwd=build, env=env)
    if f"replaying {ENTRY} with --fresh" not in out:
        raise RuntimeError(f"Missing full replay confirmation\n{out}")
    print(f"leanchecker --fresh replayed {ENTRY} and all imported declarations", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--openai", required=True, type=Path)
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--sources", action="store_true", help="check only the source graphs")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--fresh", action="store_true", help="also replay from an empty environment")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    if args.sources and args.fresh:
        parser.error("--sources excludes --fresh")
    if not args.sources and not args.mathlib:
        parser.error("--mathlib is required to build the proof")

    external = args.openai.resolve()
    v.revision(external, v.OAI)
    upstream = external / "lean"
    toolchain = (v.HERE / "lean-toolchain").read_text().strip()
    if (upstream / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError("Lean toolchain mismatch")
    print(f"openai/math {v.OAI}")
    with tempfile.TemporaryDirectory(prefix="abc-records-") as tmp:
        build = Path(tmp)
        graph = sources(upstream, build)
        if args.sources:
            return
        libraries = v.math_paths(args.mathlib.resolve(), upstream)
        env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, [build, *libraries])))
        version = v.command("lean", "--version", cwd=build, env=env).strip()
        if v.LEAN not in version or "version 4.34.1," not in version:
            raise RuntimeError(f"Incorrect Lean build {version}")
        print(version)
        print(f"mathlib4 {v.MATHLIB}", flush=True)
        v.build_all({m: g for m, g in graph.items() if m != ENTRY},
                    build, args.workers, env)
        check_entry(build, env)
        replay(graph, build, env)
        if args.fresh:
            fresh(build, env)


if __name__ == "__main__":
    main()
