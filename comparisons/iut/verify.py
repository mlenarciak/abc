"""Replay the signed corollary using a built checkout of the cited IUT result."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path


REVISION = "cc0b3f63d7028561f4f2bcf53d364d73acc45549"


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 comparisons/iut/verify.py /path/to/built/iut")
    iut = Path(sys.argv[1]).resolve()
    revision = subprocess.check_output(["git", "-C", iut, "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION:
        sys.exit(f"Expected IUT revision {REVISION}, found {revision}")
    source = Path(__file__).with_name("ConditionalABC.lean").resolve()
    project_lib = iut / ".lake/build/lib/lean"
    if not (project_lib / "Iut/MainTheorem.olean").is_file():
        sys.exit("Run 'lake build Iut.MainTheorem' in the pinned checkout first.")
    libraries = sorted((iut / ".lake/packages").glob("*/.lake/build/lib/lean"))
    print(f"IUT revision {revision}", flush=True)
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory() as output:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, project_lib, *libraries])))
        module = Path(output) / "ConditionalABC.olean"
        subprocess.run(["lean", "-DwarningAsError=true", "-R", source.parent, "-o", module, source],
                       cwd=output, env=env, check=True)
        subprocess.run(["leanchecker", "--verbose", "ConditionalABC"], cwd=output, env=env, check=True)


if __name__ == "__main__":
    main()
