"""Materialize the local Lean variants from pinned sources and a small source patch.

This module reads openai/math without modifying it. Generic import and
namespace changes are separate from mathematical edits in digits.patch.
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import re

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
INPUT_SHA256 = "4cac6e868629ea884bf442f0d6a7d2f9b3c6f79692b4a698afab3c2438d9c876"
OUTPUT_SHA256 = "4866f6d395f7c13fb1651d889ead47093d93763610cf0fda74a6c745ef955704"
COMPACT_SHA256 = "ea382f1183793958dc0023e52cfb30d516e69c3b6c92f39caa25f2076897aed5"
ABC = "OAI.NumberTheory.ABC"
LOCAL = ABC + ".DigitTransport"
PROGRAM = Path(__file__).with_name("digits.patch")

# Dependency cones for the new Scale and Params structures respectively.
SCALE = """
Scale ScaleBounds ScalePower ScaleLogs Probes
Assembly.Decode Assembly.Split
Cost.Data Cost.DataBasic Cost.FinalAssembly Cost.FinalNumbers Cost.FinalSelect
Cost.Main Cost.MarkedResult Cost.MarkedSpec Cost.RestoreResult Cost.RestoreSpec
Cost.Stack Cost.StackBoundApply Cost.StackBoundInterface Cost.TailResult Cost.TailSpec
""".split()
PARAMS = """
Assembly Bounds Controlled Criterion OneTarget Params Primes Rational.Deduction
Fold.BoxExpansion Fold.BoxScales Fold.CongruenceBridge Fold.ElementaryMove
Fold.Encoding Fold.ExpansionBounds Fold.IntegralWord Fold.Network
Fold.NetworkConstruction Fold.PaddedPath Fold.Padding Fold.SimultaneousTransport
Fold.SmallMasks Price.Budget Price.Obstruction Price.RepeatedTarget
""".split()
MODULES = {m: m for m in SCALE}
MODULES.update({"Effective." + m: m for m in PARAMS})
NOTICE = """/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/"""


def digest(data: dict[str, bytes]) -> str:
    h = hashlib.sha256()
    for name in sorted(data):
        h.update(name.encode() + b"\0" + data[name] + b"\0")
    return h.hexdigest()


def read_abc(upstream: Path) -> dict[str, bytes]:
    """The input directory is the lean subdirectory of openai/math."""
    base = upstream / "OAI/NumberTheory/ABC"
    names = set(MODULES) | {"Assembly.Plan", "Assembly.Estimates"}
    return {m: (base / (m.replace(".", "/") + ".lean")).read_bytes() for m in names}


def base_sources(files: dict[str, bytes]) -> dict[str, str]:
    def redirect(match: re.Match[str]) -> str:
        m = match[2]
        return match[1] + "DigitTransport." + MODULES[m] if m in MODULES else match[0]

    result = {}
    for name, local in MODULES.items():
        text = files[name].decode()
        old = ABC + (".Effective" if name.startswith("Effective.") else "")
        for word in ("namespace", "end"):
            text = text.replace(word + " " + old, word + " " + LOCAL)
        text = re.sub(r"(import (?:all )?)OAI\.NumberTheory\.ABC\.([\w.]+)", redirect, text)
        if name.startswith("Cost."):
            extra = " " + ABC + ".Cost.StackBound" if name == "Cost.StackBoundApply" else ""
            text = re.sub(r"^namespace " + re.escape(LOCAL) + r"[^\n]*",
                          lambda m: m[0] + "\nopen " + ABC + ".Cost" + extra,
                          text, flags=re.MULTILINE)
        # Reuse only the three blocks needed for constructing a single target.
        if name == "Assembly.Split":
            text = text[:text.index("namespace Network")] + text[text.index("/-- Split the transport error"):]
            text = text[:text.index("/-- Eventual splitting")] + "end " + LOCAL + ".Assembly\n"
        if name == "Effective.Rational.Deduction":
            text = text[:text.index("/-! ### The criterion input")] + "end " + LOCAL + ".Rational\n"
        result[local] = text
    plan = files["Assembly.Plan"].decode()
    estimates = files["Assembly.Estimates"].decode()
    result["Assembly.Fit"] = (
        "module\npublic import DigitTransport.ScalePower\n"
        "public import OAI.NumberTheory.ABC.Polar.Moments\n\n"
        "@[expose] public section\nnamespace " + LOCAL + "\n"
        + estimates[estimates.index("namespace Scale"):estimates.index("namespace Assembly.Plan")]
        + "namespace Assembly\n"
        + plan[plan.index("/-- Compatible multiplicity"):plan.index("end " + ABC + ".Assembly")]
        + "end Assembly\nend " + LOCAL + "\n"
    )
    return result


def apply_patch(base: dict[str, str], program: Path) -> dict[str, str]:
    """Accept only exact-context hunks in the bundled unified diff."""
    result = dict(base)
    for section in program.read_text().split("--- ")[1:]:
        filename, target, hunks = section.split("\n", 2)
        module = filename.removeprefix("a/").removesuffix(".lean").replace("/", ".")
        if target != "+++ b/" + filename[2:] or module not in base:
            raise ValueError(f"Unexpected section {filename}")
        old = base[module].splitlines(keepends=True)
        new, pos = [], 0
        for hunk in hunks.split("@@ -")[1:]:
            meta, edits = hunk.split("\n", 1)
            location = re.fullmatch(r"(\d+)(?:,(\d+))? \+\d+(?:,\d+)? @@", meta)
            if location is None:
                raise ValueError(f"Bad hunk {meta}")
            offset = int(location[1]) - (0 if location[2] == "0" else 1)
            if not pos <= offset <= len(old):
                raise ValueError(f"Misplaced hunk {module} {meta}")
            new.extend(old[pos:offset])
            pos = offset
            for line in edits.splitlines(keepends=True):
                if line[0] in " -":
                    if old[pos] != line[1:]:
                        raise ValueError(f"Context differs at {module}, line {pos+1}")
                    pos += 1
                if line[0] in " +":
                    new.append(line[1:])
        result[module] = "".join(new + old[pos:])
    return result


def materialize(base: dict[str, str], program: Path) -> dict[str, bytes]:
    return {
        "DigitTransport." + m: text.replace("module\n", "module\n\n" + NOTICE + "\n", 1).encode()
        for m, text in apply_patch(base, program).items()
    }


def digit_sources(upstream: Path, *, compact: bool = False) -> dict[str, bytes]:
    """Return Lean module names and source bytes, ready for a scratch build."""
    files = read_abc(upstream)
    if digest(files) != INPUT_SHA256:
        raise ValueError(f"Use lean/ from openai/math {PIN}")
    program = PROGRAM.parent.parent / "compact" / "digits.patch" if compact else PROGRAM
    result = materialize(base_sources(files), program)
    if digest(result) != (COMPACT_SHA256 if compact else OUTPUT_SHA256):
        raise ValueError("Unexpected digit source changes")
    return result
