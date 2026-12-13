# Follow the integer abc proof

[Theorem](../../lean/IntegerABC.lean) · [Paper](../../integer-abc.pdf) · [Proof check](../../lean/README.md) · [Verification report](../../lean/VERIFICATION.txt)

The offline index shows the source of each project declaration, the statements that use it, and one shortest path from a selected theorem. The first 26 entries have short explanations. Start at `IntegerABC.integer_abc`, choose **Remove signs**, then follow the links to **Find the contradiction**. That step splits into the construction of an example and its exclusion.

## Read the proof offline

With a checkout of this repository and Python 3.11 or later, run this from the repository root. Choose a new filename.

```sh
python3 -B everything-else/proof-index/render.py --out integer-abc.html
```

Open `integer-abc.html` in a browser. The file includes the index and all 602 project sources. Search and navigation work offline without Lean. The links to GitHub open pinned files when online.

## What the index measures

| Checked statement | Files reached | Project declarations | Of these, theorems | Library references |
| --- | ---: | ---: | ---: | ---: |
| `IntegerABC.integer_abc` | 539 | 13,643 | 9,978 | 8,226 |
| `IntegerABC.classicalABCInt` | 540 | 13,646 | 9,980 | 8,227 |
| `IntegerABC.integer_abc_power` | 539 | 13,645 | 9,978 | 8,226 |
| `ABCHeight.Direct.positive` | 538 | 13,631 | 9,965 | 8,218 |
| Union | 540 | 13,658 | 9,989 | 8,227 |

[Trace.lean](Trace.lean) follows the names returned by `ConstantInfo.getUsedConstantsAsSet`, including references from types, bodies and private proofs. The theorem column counts Lean's `thmInfo` entries, including generated helpers. Expansion stops at the first library reference. The union reaches 6,824 declarations in Mathlib, 1,383 in Init and 20 in Batteries. The build also imports 62 modules without reached declarations. They can provide notation, tactics or additional results.

This index describes the [published proof](../../lean/README.md#attribution) and its reliance on OpenAI's work. The separate Lean check verifies the declarations. The graph and the explanations are reading aids.

## Recreate the index from Lean

In a fresh checkout, follow the [setup instructions](../../lean/README.md#reproduce-the-check) through the cache download. From the repository root, use `--keep` when running the check so the tracer can read that build.

```sh
work=$(mktemp -d)
(cd lean && python3 -B check.py --workers 2 --fresh --keep "$work/build")
python3 -B everything-else/proof-index/retrace.py --build "$work/build" --out "$work/index"
```

The [tracer](retrace.py) checks the source hashes against the retained build and compares the complete uncompressed graph to [the saved graph](integer-declarations.json.gz). Only use a trusted build. The output includes the HTML, JSON and tab-separated tables for modules, theorems and totals. An optional [Playwright check](smoke.cjs) tests navigation on two screen sizes. With Playwright for Node and Chrome installed, run `CHROME=/path/to/chrome node everything-else/proof-index/smoke.cjs "$work/index/integer-abc.html"`.
