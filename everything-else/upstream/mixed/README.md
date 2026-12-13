# A shared interpolation budget for the effective radical inequality

[Results](../../proofs/00t-smaller-integer-abc-cutoffs.md) · [Entry file](ABCCap.lean) · [Source hashes](sources.json) · [Verification](VERIFICATION.txt)

[Paper 00U](../../papers/shared-interpolation.pdf) · [TeX](../../papers/shared-interpolation.tex)

Count the total degrees across all Witt slots at once. The common linear system in [MixedLinear](MixedLinear.lean) and its transfer in [MixedResolve](MixedResolve.lean) reduce the index to 22 at exponent 11/10.

The signed inequality is in [CapSigned](CapSigned.lean). The finite search returns all ties in [CapSearch](CapSearch.lean). The files in this directory supply the changes to the earlier proofs. The verifier assembles a complete source tree from the files matching the hashes in this version’s manifest.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --mixed --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

Lean 4.34.1 compiled 669 reachable modules with warnings treated as errors. Of these, 514 come unchanged from [OpenAI’s release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The entry file reports the axioms of 36 declarations. The only dependencies listed are `propext`, `Classical.choice` and `Quot.sound`. The checker replayed each module against its imports and then repeated the check from an empty environment, including library declarations.

The paper distinguishes written arguments from Lean declarations. A theorem with an explicit hypothesis remains conditional on that hypothesis after verification.
