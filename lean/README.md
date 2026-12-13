# Verify integer abc

[The Lean theorem](IntegerABC.lean) · [Paper](../integer-abc.pdf) · [Source hashes](sources.json) · [Check output](VERIFICATION.txt)

`IntegerABC.integer_abc` states the inequality for every real $\varepsilon>0$. It proves a single positive constant works for **all** primitive triples, including signed ones. `IntegerABC.classicalABCInt` gives the original [LANA statement](Proof/Iut/Abc/Classical.lean). For positive integers $p,q$, `IntegerABC.integer_abc_power` removes the multiplier at the explicit cutoff.

## Reproduce the check

Start in this folder with Git, Python 3.11 or later and Lean 4.34.1 including Lake and `leanchecker`. Elan selects the version from [lean-toolchain](lean-toolchain). On Linux run

```sh
lake exe cache get
python3 -B check.py --workers 2 --fresh
```

The Python command compiles all 602 project modules in a clean directory, treats warnings as errors, checks the four axiom reports, and replays all project modules against their imports. `--fresh` adds a second replay from the empty environment, including library declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

For an incremental editor build use `lake build`. To inspect just the file hashes and import graph without installing Lean, run `python3 -B check.py --sources`. With a separate, already built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) use `--mathlib /path/to/mathlib4`. All [dependency revisions](versions.json) are pinned.

## Follow the argument

The [offline proof index](../everything-else/proof-index/README.md) lets you follow the references in a proof and read the Lean source at each step.

| Step | File |
| --- | --- |
| Quantifiers and positive constant | [IntegerABC](IntegerABC.lean) |
| Sign normalization and powers | [IntegerPowers](Proof/IntegerPowers.lean) |
| From a logarithmic threshold to a uniform bound | [IntegerDirect](Proof/IntegerDirect.lean) |
| Comparing the radical and height | [ShiftABC](Proof/ShiftABC.lean) and [ShiftConfirmed](Proof/ShiftConfirmed.lean) |
| Polynomial conditions and parameter choices | [ShiftCount](Proof/ShiftCount.lean) and [DigitParameters](Proof/DigitParameters.lean) |
| From Witt jets to the obstruction | [Assembly](Proof/DigitTransport/Assembly.lean) and [Obstruction](Proof/DigitTransport/Price/Obstruction.lean) |

## Attribution

This derivation uses [OpenAI’s proof of abc](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). [Proof/OAI](Proof/OAI/) contains 515 unmodified modules from that release under its [Apache 2.0 license](LICENSE-openai). [DigitTransport](Proof/DigitTransport/) contains 47 adaptations. The [change record](../everything-else/upstream/refinements/README.md#source-modifications) describes the source transformation. The remaining 40 modules include shared statements and elementary lemmas. [Classical.lean](Proof/Iut/Abc/Classical.lean) comes from the LANA Project.

The verifier rejects imports of either upstream abc main theorem file. Both the paper and the code rely on OpenAI’s underlying results. The [other studies](../everything-else/README.md) have separate verification records.
