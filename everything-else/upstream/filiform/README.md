# Filiform masks for effective abc

[Paper](../../papers/filiform-masks.pdf) · [TeX](../../papers/filiform-masks.tex) · [Compare the estimates](../../proofs/00t-smaller-integer-abc-cutoffs.md) · [Lean entry](ABCFiliform.lean)

A two-generator nilpotent group reduces the number of free coordinates in the Witt decoder from cubic to quadratic in the length $s$. This reduces the leading power in the height calculation from 19 to 14. For exponent $11/10$ the index in the effective inequality falls from 18 to 14. The cutoff is still far too large to enumerate.

| Step | File |
| --- | --- |
| The group and the Pascal representation | [Group](FilGroup.lean) · [Embedding](FilEmbedding.lean) |
| The projection and the center reader | [Recovery](ThinRecover.lean) · [Orbit](ThinOrbitProof.lean) |
| The two interpolation lines and word bounds | [Hermite](FilHermiteMain.lean) · [Prefixes](FilOffset.lean) · [Repair](FilRepair.lean) |
| Exact loss and height cost | [Inequality](BezoutCertified.lean) · [Cost comparison](BezoutCost.lean) |
| Signed integers, index and sharp factors | [Signed](WideCapSigned.lean) · [Arithmetic rule](WideCapCut.lean) · [Examples](ExpandedExamples.lean) |
| All maximizers, including ties | [Window](WideCapWindow.lean) · [Search](../widecap/WideCapSearch.lean) |

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --filiform --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

The [manifest](sources.json) pins every file. This directory supplies 94 modules. The verifier takes 114 unchanged local modules from the earlier versions and 511 from [OpenAI's proof](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). Module names recur across versions. The verifier selects each file by its exact hash.

The [verification record](VERIFICATION.txt) covers 719 modules compiled with warnings as errors, 85 axiom reports, replay against the imports and a second replay from the empty environment. The only axioms listed are `propext`, `Classical.choice` and `Quot.sound`. The paper's separate lower bound within a specified cost model is a written argument.

For the [numerical indices](index14.txt) and [finite checks](ARITHMETIC.txt) run these commands from this directory with Python 3.11 or newer.

```sh
python3 -B index14.py
python3 -B check_words.py
python3 -B check_thin.py
python3 -B check_projection.py
python3 -B check_witt.py
```
