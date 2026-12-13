"""Recompute the finite interpolation rank used in Paper 15."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    source = Path(__file__).with_suffix(".cpp")
    compiler = os.environ.get("CXX") or shutil.which("c++")
    if not compiler:
        sys.exit("Install a C++17 compiler or set CXX to its path.")
    expected = [
        "Layer size 6160",
        "High coefficient count 9420",
        "Matrix 10080 x 9420 over F_65521",
        "Rank 9420",
        "PASS",
    ]
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "trace_four_rank"
        subprocess.run([compiler, "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(source), "-o", str(binary)], check=True)
        run = subprocess.run([str(binary)], check=True, text=True, stdout=subprocess.PIPE)
    if run.stdout.splitlines() != expected:
        sys.exit(f"Unexpected rank replay output\n{run.stdout}")
    print(run.stdout, end="")


if __name__ == "__main__":
    main()
