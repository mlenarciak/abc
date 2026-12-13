# Clipped counts, square divisors and Witt carries

[Results](../../proofs/00o-clipped-count-and-square-divisors.md) · [Entry file](ABCAdvances.lean) · [Source hashes](sources.json) · [Verification](VERIFICATION.txt)

The 65 files here extend the [654-module project](../switches/README.md). [JointUniform](JointUniform.lean) gives an explicit height, [QuadInversion](QuadInversion.lean) handles moving square divisors and [CarryLegendre](CarryLegendre.lean) identifies a one-dimensional kernel. Eleven files are shared with the [width proof](../width/README.md).

[IntegerMultiplier](IntegerMultiplier.lean) treats every positive integer multiplier. Its uniqueness theorem takes four exponentials as a premise. The radical and square-divisor estimates do not require that premise.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From the parent `upstream/` directory run

```sh
python3 -B -u verify.py --advances --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

Lean 4.34.1 compiled 719 reachable modules with warnings treated as errors. Of these, 519 come unchanged from [OpenAI’s release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The entry file reports the axioms of 120 declarations. The only dependencies listed are `propext`, `Classical.choice` and `Quot.sound`. The checker replayed each module against its imports and then repeated the check from an empty environment, including library declarations.

The paper distinguishes written arguments from Lean declarations. A theorem with an explicit hypothesis remains conditional on that hypothesis after verification.

## Numerical checks

From this directory, each command uses Python's standard library. Run without optimization so assertions are active.

```sh
for check in clipped_surplus quad_check check_commutator
do
  python3 -B "checks/$check.py" | diff -u "checks/$check.txt" -
done
```

[Clipped integral](checks/clipped_surplus.txt) · [Square-divisor tests](checks/quad_check.txt) · [Commutators](checks/check_commutator.txt)
