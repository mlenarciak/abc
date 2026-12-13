# Sharp width in placewise approximation

[Results](../../proofs/00n-sharp-width.md) · [Entry file](ABCSharpWidth.lean) · [Source hashes](sources.json) · [Verification](VERIFICATION.txt)

[CollectWidth](CollectWidth.lean) records matching leading logarithmic coefficients for the upper estimate and an integral example. [FiniteTransfer](FiniteTransfer.lean) gives the finite congruence version.

The import graph uses nine files here and eleven from [advances](../advances/README.md). It contains neither an abc endpoint nor a hypothesis asserting abc.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --width --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

Lean 4.34.1 compiled 267 reachable modules with warnings treated as errors. Of these, 247 come unchanged from [OpenAI’s release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The entry file reports the axioms of 14 declarations. The only dependencies listed are `propext`, `Classical.choice` and `Quot.sound`. The checker replayed each module against its imports and then repeated the check from an empty environment, including library declarations.

The paper distinguishes written arguments from Lean declarations. A theorem with an explicit hypothesis remains conditional on that hypothesis after verification.
