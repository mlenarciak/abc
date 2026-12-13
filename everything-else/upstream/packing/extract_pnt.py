"""Extract only complete new files from OpenAI's pinned Lean 4.34.1 patch.

No files from an existing checkout are modified. The supplied output
directory is for generated copies of the upstream PNT modules only.
"""
import hashlib
from pathlib import Path
import re
import sys

modules = (
    "ZetaFive/Sobolev", "ZetaFive/Fourier", "ZetaFive/SmoothExistence",
    "Catalan/OrdinaryZetaZeroFree", "Catalan/OrdinaryZetaContinuation",
    "Catalan/WienerFourier", "Catalan/WienerLimits", "Catalan/WienerBounds",
    "Catalan/Wiener", "Catalan/Consequences",
)


def extract(patch, out):
    raw = patch.read_bytes()
    digest = "0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82"
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("Unexpected patch digest")
    sections = raw.decode().split("diff --git a/")
    for name in modules:
        path = f"PrimeNumberTheoremAnd/{name}.lean"
        section, = [s for s in sections if s.startswith(path+" ")]
        lines = section.splitlines()
        if "new file mode 100644" not in lines or "--- /dev/null" not in lines:
            raise ValueError(path)
        k = lines.index("+++ b/"+path) + 1
        count = int(re.fullmatch(r"@@ -0,0 \+1,(\d+) @@", lines[k])[1])
        data = lines[k+1:]
        if len(data) != count or not all(t.startswith("+") for t in data):
            raise ValueError(path)
        dest = out/path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_text("".join(t[1:]+"\n" for t in data))
        print(path)


if __name__ == "__main__":
    extract(Path(sys.argv[1]), Path(sys.argv[2]))
