"""Build the stand-alone research notes, or selected stems, with pdfLaTeX."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

directory = Path(__file__).resolve().parent
december_fourteen = {"inverse-witt-units", "witt-rounding", "inverse-witt-frontier",
                     "witt-degree-pairs", "scalar-separation", "three-shifts",
                     "mixed-witt-degrees", "amplitude-descent"}
december_thirteen = {"airy-endpoint", "counting-exceptional-abc", "spectral-packing"}


def render(tex):
    if not tex.is_file() or tex.parent != directory or tex.suffix != ".tex":
        raise ValueError(f"Unknown article {tex.name!r}")
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / tex.name
        shutil.copyfile(tex, source)
        recent = tex.stem in december_thirteen or tex.stem in december_fourteen
        if tex.stem in december_fourteen:
            epoch = "1797206400"
        elif tex.stem in december_thirteen:
            epoch = "1797192000"
        else:
            epoch = "1797033600"
        env = dict(os.environ, SOURCE_DATE_EPOCH=epoch,
                   FORCE_SOURCE_DATE="1", TZ="UTC")
        for _ in range(3 if recent else 2):
            proc = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", tex.name],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, errors="replace")
            if proc.returncode:
                raise RuntimeError(proc.stdout[-1800:])
        log = source.with_suffix(".log").read_text(errors="replace")
        for line in log.splitlines():
            if any(w in line for w in ("Warning:", "Overfull", "Missing character")):
                print(f"{tex.name}  {line}")
                if any(w in line for w in ("undefined", "multiply defined",
                                           "Missing character")):
                    raise RuntimeError(line)
        pdf = source.with_suffix(".pdf")
        shutil.copyfile(pdf, tex.with_suffix(".pdf"))
        print(f"{pdf.name}  {pdf.stat().st_size} bytes", flush=True)


if __name__ == "__main__":
    files = ([directory / f"{stem}.tex" for stem in sys.argv[1:]]
             or sorted(directory.glob("*.tex")))
    for path in files:
        render(path)
