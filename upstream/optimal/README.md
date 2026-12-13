# Optimal multipliers in the shifted estimate

[Note 00I](../../proofs/00i-optimal-multiplier.md) · [Paper](../../papers/the-optimal-abc-multiplier.pdf) · [Endpoint checks](ABCOptimal.lean) · [Transcript](VERIFICATION.txt)

Start with [the pinned dependencies](../README.md#reproduction-on-linux). In the `upstream` directory run

```sh
python3 -B -u verify.py --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --optimal --fresh
```

The [manifest](sources.json) fixes 637 modules. The 624 in the [direct proof](../direct/README.md) are unchanged. Four additional modules from [OpenAI's effective proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective) provide the exact definitions and search machinery. They are `OptimalMultiplier`, `Search`, `PrimitiveRecursion` and `EffectiveBound`. The remaining nine modules are here. The graph excludes both upstream abc main files and the two local bridges to their conclusions.

The checker builds with warnings as errors and checks 34 axiom reports, eight in the underlying derivation and 26 in [ABCOptimal](ABCOptimal.lean). The source hashes match a separately assembled offline copy. The recorded transcript is from that copy. The checkout-based build also passed module-by-module replay. The offline build includes the additional replay from an empty environment.

| Question | Lean source |
|---|---|
| Which index works, and how much smaller is it? | [IndexComparison](IndexComparison.lean) |
| Which witness excludes a high triple? | [WitnessTail](WitnessTail.lean), [Surplus](Surplus.lean) |
| Which triples attain the maximum? | [ReducedSearch](ReducedSearch.lean) |
| When can a rational score tie? | [RationalTies](RationalTies.lean) |
| How do the winners move with the exponent? | [Envelope](Envelope.lean) |
| Does the reduced list recover the original optimal value? | [OptimalBridge](OptimalBridge.lean) |
| Can one certify the recursion? | [SmallComputable](SmallComputable.lean) |

No enumeration up to these heights has been carried out. The theorem concerns the correctness of the finite procedure.
