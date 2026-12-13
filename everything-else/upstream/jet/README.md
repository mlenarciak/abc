# A smaller search for the integer abc multiplier

[Results](../../proofs/00t-smaller-integer-abc-cutoffs.md) · [Entry file](ABCJet.lean) · [Source hashes](sources.json) · [Verification](VERIFICATION.txt)

[Paper 00T](../../papers/a-smaller-integer-abc-search.pdf) · [TeX](../../papers/a-smaller-integer-abc-search.tex)

A graded derivative estimate permits a variable radius. Delaying the match between boxes reduces the height needed for a prescribed defect. The signed inequality uses index 38 at exponent 11/10.

The signed inequality is in [JetSigned](JetSigned.lean). The finite search returns all ties in [JetSearch](JetSearch.lean). The files in this directory supply the changes to the earlier proofs. The verifier assembles a complete source tree from the files matching the hashes in this version’s manifest.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --jet --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

Lean 4.34.1 compiled 666 reachable modules with warnings treated as errors. Of these, 515 come unchanged from [OpenAI’s release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The entry file reports the axioms of 73 declarations. The only dependencies listed are `propext`, `Classical.choice` and `Quot.sound`. The checker replayed each module against its imports and then repeated the check from an empty environment, including library declarations.

The paper distinguishes written arguments from Lean declarations. A theorem with an explicit hypothesis remains conditional on that hypothesis after verification.
