# From 19 to 18 in the effective abc index

[Results](../../proofs/00t-smaller-integer-abc-cutoffs.md) · [Entry file](ABCWideCap.lean) · [Source hashes](sources.json) · [Verification](VERIFICATION.txt)

[Paper 00W](../../papers/interpolation-and-the-abc-index.pdf) · [TeX](../../papers/interpolation-and-the-abc-index.tex)

Spend more of the available degree on the shared interpolation. The error now uses the inverse of $\min(115 W,s)$ while the cost still uses $W$. This reduces the index to 18 at exponent 11/10. The [separate two-moment proof](../moments/README.md) quantifies the room left in the positivity step.

The signed inequality is in [WideCapSigned](WideCapSigned.lean). The finite search returns all ties in [WideCapSearch](WideCapSearch.lean). The files in this directory supply the changes to the earlier proofs. The verifier assembles a complete source tree from the files matching the hashes in this version’s manifest.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --widecap --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

Lean 4.34.1 compiled 680 reachable modules with warnings treated as errors. Of these, 514 come unchanged from [OpenAI’s release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The entry file reports the axioms of 69 declarations. The only dependencies listed are `propext`, `Classical.choice` and `Quot.sound`. The checker replayed each module against its imports and then repeated the check from an empty environment, including library declarations.

The paper distinguishes written arguments from Lean declarations. A theorem with an explicit hypothesis remains conditional on that hypothesis after verification.
