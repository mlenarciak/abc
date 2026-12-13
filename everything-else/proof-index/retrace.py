"""Recreate and compare the offline index after the main proof check."""

import argparse
import gzip
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKER = "ffe0c94c7cbbea4bcf1c14bb92a2d0b28d40ef699237ab9203faeeec050a8f1d"


def load_checker(root):
    path = root / "check.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != CHECKER:
        raise ValueError("This utility targets the 602-module checker")
    spec = importlib.util.spec_from_file_location("project_checker", path)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=HERE.parents[1] / "lean")
    parser.add_argument("--build", type=Path, required=True,
                        help="trusted build saved with check.py --keep")
    parser.add_argument("--out", type=Path, required=True,
                        help="new directory for the HTML, graph and tables")
    args = parser.parse_args()
    root = args.project.resolve()
    out = args.out.resolve()
    build = args.build.resolve()
    if out.exists():
        parser.error("Choose a new output directory")
    checker = load_checker(root)
    libraries = checker.library(root / ".lake/packages/mathlib")
    env = dict(PATH=os.environ["PATH"], LEAN_NUM_THREADS="1",
               ELAN_TOOLCHAIN=(root / "lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str, [build, *libraries])))
    with tempfile.TemporaryDirectory(prefix="integer-index-") as tmp:
        tmp = Path(tmp)
        stage = tmp / "sources"
        graph = checker.sources(stage)
        for k in graph:
            f = checker.relative(k)
            if ((build / f).read_bytes() != (stage / f).read_bytes()
                    or not (build / f.with_suffix(".olean")).is_file()):
                raise ValueError("Invalid trusted build at " + k)
        version = checker.command("lean", "--version", cwd=tmp, env=env)
        if checker.LEAN not in version or "version 4.34.1," not in version:
            raise ValueError("Unexpected Lean revision")
        print(version.strip(), flush=True)
        print("Tracing the supplied build. This operation does not repeat replay.", flush=True)
        shutil.copyfile(HERE / "Trace.lean", tmp / "Trace.lean")
        checker.command("lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-R", ".", "Trace.lean", cwd=tmp, env=env)
        subprocess.run([sys.executable, "-B", str(HERE / "index_trace.py"), str(root),
                        "roots.tsv", "integer"], cwd=tmp, check=True)
        chart = tmp / "integer-declarations.json.gz"
        saved = HERE / chart.name
        if gzip.decompress(chart.read_bytes()) != gzip.decompress(saved.read_bytes()):
            raise ValueError("Graph differs from published index")
        print("Matched the complete declaration graph", flush=True)
        subprocess.run([sys.executable, "-B", str(HERE / "render.py"),
                        "--project", str(root), "--graph", str(chart),
                        "--out", str(tmp / "integer-abc.html")], cwd=tmp, check=True)
        out.mkdir(parents=True)
        for f in tmp.glob("integer-*"):
            shutil.copyfile(f, out / f.name)
        print("Index completed", flush=True)


if __name__ == "__main__":
    main()
