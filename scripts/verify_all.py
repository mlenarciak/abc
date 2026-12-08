#!/usr/bin/env python3
"""Compile and kernel-replay all 55 Lean 4 modules with warnings-as-errors and leanchecker.

Usage:
  MATHLIB_DIR=/path/to/built/mathlib4 python3 scripts/verify_all.py

Requires Lean 4.32.0 (`lean` and `leanchecker` on PATH) and a built checkout of
mathlib4 at revision 81a5d257c8e410db227a6665ed08f64fea08e997.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

EXPECTED_MATHLIB_REV = "81a5d257c8e410db227a6665ed08f64fea08e997"

MODULES = [
    "Iut.Abc.Classical",
    "PowerPairs",
    "BalancedPower",
    "Cubic",
    "Budget",
    "CyclotomicOrder",
    "FreyTransfer",
    "CarrierABC",
    "PythagoreanABCTransfer",
    "PythagoreanABC",
    "CuspConsecutiveABC",
    "CyclotomicAddition",
    "TriangleStep",
    "DeepTransfer",
    "Triangle",
    "Reverse",
    "TriangleForward",
    "Equivalence",
    "SplitSextic",
    "SplitABC",
    "FareyStar",
    "FreshFactor",
    "WeightedOctic",
    "NewtonOctic",
    "PullbackRadical",
    "Forward",
    "QuarticForm",
    "TraceTwo",
    "GroupDouble",
    "InteriorABC",
    "SeedDenominator",
    "IsogenyDenominator",
    "OddSumTransfer",
    "Pythagorean",
    "PythagoreanABCEndpoint",
    "RationalSlice",
    "Restricted",
    "SquareSlice",
    "Transfer",
    "TransferPairs",
    "TriangleKernel",
    "MordellQCurve",
    "RebalancedGlobalCount",
    "HeightLowerBoundED",
    "BalancedPadicLattice",
    "BennettSkinnerFrey",
    "BenchmarkDescent",
    "QuarticBenchmark",
    "PellIndex",
    "IsogenySieve",
    "DescentAlgebra",
    "Exponents",
    "Scalar",
    "LocalObstruction",
    "PrescribedFactor",
]


def parse_local_deps(lean_root: Path, mod_set: set[str]) -> dict[str, set[str]]:
    deps: dict[str, set[str]] = {}
    for mod in mod_set:
        src = (lean_root / Path(*mod.split("."))).with_suffix(".lean")
        text = src.read_text(encoding="utf-8")
        imps = set(re.findall(r"^import\s+(\S+)", text, re.M))
        deps[mod] = imps & mod_set
    return deps


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    lean_root = repo / "lean"
    mathlib_env = os.environ.get("MATHLIB_DIR")
    if not mathlib_env:
        print(
            "Error: set MATHLIB_DIR to a built mathlib4 checkout at commit "
            f"{EXPECTED_MATHLIB_REV}",
            file=sys.stderr,
        )
        return 2
    mathlib = Path(mathlib_env).resolve()

    rev = subprocess.check_output(
        ["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != EXPECTED_MATHLIB_REV:
        print(
            f"Warning: Mathlib rev is {rev}, expected {EXPECTED_MATHLIB_REV}",
            file=sys.stderr,
        )

    workers = int(os.environ.get("VERIFY_WORKERS", "6"))
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")

    libs = [mathlib / ".lake/build/lib/lean"]
    for folder in (mathlib.parent, mathlib / ".lake/packages"):
        if folder.is_dir():
            libs.extend(
                p for p in sorted(folder.glob("*/.lake/build/lib/lean")) if p.is_dir()
            )

    deps = parse_local_deps(lean_root, set(MODULES))

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp_path, *libs]))

        def run(*cmd: str) -> str:
            r = subprocess.run(
                cmd,
                cwd=tmp_path,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if r.returncode != 0:
                raise RuntimeError(
                    f"Command failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout}"
                )
            return r.stdout

        version = run("lean", "--version").strip()
        print(f"Toolchain: {version}", flush=True)
        print(f"Mathlib:   {rev}", flush=True)
        print(f"Modules:   {len(MODULES)}", flush=True)
        print("=" * 72, flush=True)

        def build_one(mod: str) -> tuple[str, float, str, str]:
            t0 = time.monotonic()
            rel = Path(*mod.split("."))
            out_olean = (tmp_path / rel).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            src_lean = (lean_root / rel).with_suffix(".lean")

            compile_out = run(
                "lean",
                "-DwarningAsError=true",
                "-R",
                str(lean_root),
                "-o",
                str(out_olean),
                str(src_lean),
            )
            check_out = run("leanchecker", mod)
            return mod, time.monotonic() - t0, compile_out, check_out

        done: set[str] = set()
        pending = set(MODULES)
        running: dict = {}
        results: dict[str, tuple[float, str, str]] = {}

        t_start = time.monotonic()
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or running:
                ready = sorted(m for m in pending if deps[m] <= done)
                while ready and len(running) < workers:
                    m = ready.pop(0)
                    pending.remove(m)
                    fut = pool.submit(build_one, m)
                    running[fut] = m

                finished, _ = wait(running.keys(), return_when=FIRST_COMPLETED)
                for fut in finished:
                    m = running.pop(fut)
                    mod, dt, compile_out, check_out = fut.result()
                    done.add(mod)
                    results[mod] = (dt, compile_out, check_out)
                    print(
                        f"[{len(done):02d}/{len(MODULES)}] OK  {mod} ({dt:.1f}s)",
                        flush=True,
                    )

        print("=" * 72, flush=True)
        print("Axiom and compiler output per module (deterministic order):", flush=True)
        for mod in MODULES:
            dt, compile_out, check_out = results[mod]
            lines = [
                ln.strip()
                for ln in (compile_out + "\n" + check_out).splitlines()
                if ln.strip()
            ]
            if lines:
                print(f"\n[{mod}]", flush=True)
                for ln in lines:
                    print(f"  {ln}", flush=True)

        total_dt = time.monotonic() - t_start
        print("\n" + "=" * 72, flush=True)
        print(
            f"ALL {len(MODULES)} MODULES COMPILED (-DwarningAsError=true) AND "
            f"KERNEL-VERIFIED BY leanchecker in {total_dt:.1f}s.",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
